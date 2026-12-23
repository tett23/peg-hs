import subprocess,sys,time,os
secs=float(sys.argv[1]); par=int(sys.argv[2]); tag=sys.argv[3]; to=float(sys.argv[4]); cmd=sys.argv[5:]
end=time.time()+secs; run=[]; n=h=0; mx=0
while time.time()<end or run:
    while len(run)<par and time.time()<end: run.append((subprocess.Popen(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE),time.time()))
    for r in run[:]:
        p,t=r; el=time.time()-t
        if p.poll() is not None:
            run.remove(r); n+=1; mx=max(mx,el)
            if p.returncode: print('rc',p.returncode,p.stderr.read()[:200])
        elif el>to:
            f=f'hang_{tag}_{h}.txt'; o=subprocess.run(['sample',str(p.pid),'2','-file',f],capture_output=True,text=True); h+=1
            print('HANG',el,f,o.stderr[-200:],flush=True)
            p.kill(); p.wait(); run.remove(r); n+=1
            if h>=3: end=0
    time.sleep(0.02)
print(tag,'runs',n,'hangs',h,'max',round(mx,2))
