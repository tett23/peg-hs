import subprocess,sys,os,re,statistics as st
b,label,rounds=sys.argv[1],sys.argv[2],int(sys.argv[3]); K=os.environ['KOKA_LIB']+'/std/'
for f,n in ((K+'core/unsafe.kk',100),(K+'core/hnd.kk',12),('big.kk',4)):
  acc={}
  for r in range(rounds):
    for o in ('--nonmoving-gc','--copying-gc'):
      p=subprocess.run([b,'lsp',f,str(n),'0'],env={**os.environ,'GHCRTS':'-S '+o},capture_output=True,text=True)
      a=acc.setdefault(o,{0:[],1:[],'cpu0':[],'cpu1':[],'sync':[],'req':[]})
      for l in p.stderr.splitlines():
        m=re.match(r'\s*\d+\s+\d+\s+\d+\s+([\d.]+)\s+([\d.]+)\s.*Gen:\s+(\d)',l)
        if m: g=int(m[3]); a[g].append(float(m[2])*1e3); a['cpu%d'%g].append(float(m[1])*1e3)
        m=re.match(r'# sync\s+([\d.]+)',l)
        if m: a['sync'].append(float(m[1])*1e3)
      a['req'].append(p.stdout.strip().split(' ',3)[-1])
  for o,a in acc.items():
    s=lambda v: f'n={len(v)} med={st.median(v):.0f} max={max(v):.0f}' if v else 'n=0'
    print(label,os.path.basename(f),o,'| gen0 elapsed',s(a[0]),'| gen1 elapsed',s(a[1]),'| gen0 cpu',s(a['cpu0']),'| gen1 cpu',s(a['cpu1']),'| sync',s(a['sync']),'|',a['req'][0],flush=True)
