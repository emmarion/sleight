import sys,gzip,re,collections
cnt=collections.Counter(); tm=collections.Counter(); mx={}; slow=[]; last=None
pat=re.compile(r'T (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)')
for ln in gzip.open(sys.argv[1],'rt'):
    m=pat.search(ln)
    if not m: continue
    mv,i,dt,dw,t1,nl,nr=map(int,m.groups())
    cnt[i]+=1; tm[i]+=dt
    if dt>mx.get(i,(0,0))[0]: mx[i]=(dt,mv)
    if dt>10**10: slow.append((mv,i,round(dt/1e9,1),nl,nr))
    last=(mv,round(t1/1e9),nl,nr)
print("last mv,cpu,nL,nR",last)
for i in sorted(cnt,key=lambda k:-tm[k]): print(i,cnt[i],"%.1fs"%(tm[i]/1e9),"max %.2fs@%d"%(mx[i][0]/1e9,mx[i][1]))
print("slow>10s",slow[:30])
