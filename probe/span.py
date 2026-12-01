import sys, math
L2=math.log10(2)
def lg(s):
    s=s.decode() if isinstance(s,bytes) else s
    if s=='0': return -math.inf
    return len(s)-1+math.log10(float(s[:17]) / 10**(min(len(s),17)-1))
def lse(a,b):
    if a==-math.inf: return b
    if b==-math.inf: return a
    m=max(a,b); return m+math.log10(10**(a-m)+10**(b-m))
def runs(tk,i,n):
    out=[]
    for _ in range(n):
        b=tk[i]; i+=1
        if b==b'2':
            fw,k,v,a,c,x,np_=tk[i:i+7]; i+=7
            P,i=runs(tk,i,int(np_)); nq=int(tk[i]); i+=1
            Q,i=runs(tk,i,nq)
            out.append(('T',int(k),v,int(a),int(c),P,Q))
        elif b==b'3':
            out.append(('G',int(tk[i]),int(tk[i+1]))); i+=2
        else:
            out.append(('R',int(b),tk[i])); i+=1
    return out,i
def size(r):
    if r[0]=='R': return lg(r[2])
    if r[0]=='G':
        p,M=r[1],r[2]
        return (2*p+3)*L2+math.log10((1-16.0**(-M))*16/15) if M<50 else (2*p+3)*L2+math.log10(16/15)
    _,k,v,a,c,P,Q=r
    s=-math.inf
    for x in P+Q: s=lse(s,size(x))
    s=s+math.log10(k) if s>-math.inf else s
    lv=lg(v)
    if a==1: vs=lse(lv+math.log10(k), math.log10(c*k*(k-1)/2) if c else -math.inf)
    else:
        off=c/(a-1)
        vs=lse(lv, math.log10(off) if off else -math.inf)+ (k*math.log10(a) - math.log10(a-1))
    return lse(s,vs)
def side(rs):
    if rs and rs[-1][0]=='R' and rs[-1][1]==0: rs=rs[:-1]
    s=-math.inf; big=None
    for r in rs: s=lse(s,size(r))
    return s
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
q,h=tk[i],tk[i+1]; i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL)
nR=int(tk[i]); R,i=runs(tk,i+1,nR)
sl,sr=side(L),side(R)
print("q",q,"nL",nL,"nR",nR,"log10 L",sl,"log10 R",sr,"log10 span",lse(sl,sr))
for nm,rs in (('L',L),('R',R)):
    top=sorted(((size(r),j,r[0],r[1] if r[0]!='R' else None) for j,r in enumerate(rs)),reverse=True)[:4]
    print(nm,top)
if len(sys.argv)>2:
    for r in R[-12:]: print(r[0], r[1], (size(r)) if r[0]!='T' else r[:4])
