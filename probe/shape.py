import sys
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
q,h=tk[i],tk[i+1]; i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL)
nR=int(tk[i]); R,i=runs(tk,i+1,nR)
def bl(r):
    if r[0]=='R': return len(r[2])  # decimal digits
    return r
for nm,rs in (('L',L),('R',R)):
    print(nm,len(rs))
    # segment summary: print runs whose decimal length >= thr with index
    thr=int(sys.argv[2]) if len(sys.argv)>2 else 50
    big=[(j,r[1] if r[0]=='R' else r[0],bl(r) if r[0]=='R' else r[1:3]) for j,r in enumerate(rs) if r[0]!='R' or len(r[2])>=thr]
    print(len(big)); print(big[:40]); print(big[-20:])
