import sys
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
q,h=tk[i],tk[i+1]; i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL)
nR=int(tk[i]); R,i=runs(tk,i+1,nR)
def f(r):
    if r[0]=='R':
        s=r[2].decode(); return "%d^%s"%(r[1], s if len(s)<8 else "d%d"%len(s))
    return str(r[:3])
side={'L':L,'R':R}[sys.argv[2]]
for a in sys.argv[3:]:
    x,y=map(int,a.split(':')); print(a,' '.join(f(r) for r in side[x:y]))
