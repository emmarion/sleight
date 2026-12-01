import sys
sys.set_int_max_str_digits(0)
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
q,h=tk[i],tk[i+1]; i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL); nR=int(tk[i]); R,i=runs(tk,i+1,nR)
def f(r):
    if r[0]=='R':
        s=r[2].decode(); return "%d^%s"%(r[1], s if len(s)<8 else "d%d"%len(s))
    return str(r[:3])
print('q',q,'h',h)
print('L',' '.join(f(r) for r in L[:40]))
print('R',' '.join(f(r) for r in R[:60]))
big=[(j,len(r[2])) for j,r in enumerate(R) if r[0]=='R' and len(r[2])>30]
print('Rbig',len(big), big[:12], big[-4:])
bigL=[(j,len(r[2])) for j,r in enumerate(L[:300000]) if r[0]=='R' and len(r[2])>30]
print('Lbig',len(bigL), bigL[:12])
print('nonR',[(j,r[:3]) for j,r in enumerate(L) if r[0]!='R'][:6], [(j,r[:3]) for j,r in enumerate(R) if r[0]!='R'][:6])
