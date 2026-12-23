#!/bin/sh
# Counts the runs of hang.c that stop, on macOS.
#
#   KOKA=MIMOID/languages/koka hang.sh LIBPEGHS SECONDS WORKDIR
#
# LIBPEGHS is the output of scripts/build-peghs.sh, and KOKA has
# grammar/Koka.hpeg and lib/std (mimoid 4a9596f). delay.c delays the mark
# thread by DELAY_US (default 2000) before it locks
# nonmoving_large_objects_mutex; DELAY_US=none leaves it out. GHCRTS is passed
# on. A run that takes 20 s counts as a hang: loop.py writes the stacks to
# WORKDIR and stops it. The last line has the numbers of runs and hangs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "$1" && pwd)
koka=$(cd "$KOKA" && pwd)
mkdir -p "$3"
cd "$3"
python3 -c 'import json, sys; json.dump({"grammar": open(sys.argv[1]).read(), "entry": None, "imports": {}}, open("req.json", "w"))' "$koka/grammar/Koka.hpeg"
{ echo "$koka/lib/std/core.kk"; find "$koka/lib/std/core" -name '*.kk' | sort; } > files.txt
cc -O1 -I"$lib/include" "$here/hang.c" -L"$lib/lib/shared" -lpeghs -Wl,-rpath,"$lib/lib/shared" -o hang
cc -O1 -dynamiclib "$here/delay.c" -o delay.dylib
if [ "${DELAY_US:-2000}" = none ]; then
  exec python3 "$here/loop.py" "$2" 2 hang 20 ./hang 3 3 4
fi
rts=$(find "$lib/lib/shared" -name 'libHSrts*_thr*' | head -n 1)
IP_OFF=$(nm "$rts" | awk '/ _nonmoving_large_objects_mutex$/ { print $1 }')
IP_US=${DELAY_US:-2000}
export IP_OFF IP_US
exec python3 "$here/loop.py" "$2" 2 hang 20 env DYLD_INSERT_LIBRARIES="$PWD/delay.dylib" ./hang 3 3 4
