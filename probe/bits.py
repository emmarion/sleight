import sys
sys.set_int_max_str_digits(0)
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
fn=sys.argv[1]; lo=int(sys.argv[2])
tk=open(fn,'rb').read().split()
i=3 if tk[0]==b'C' else 0
i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL)
nR=int(tk[i]); R,i=runs(tk,i+1,nR)
out=[]
for j,r in enumerate(R[:int(sys.argv[3])] if len(sys.argv)>3 else R):
    if r[0]=='R' and len(r[2])>=lo:
        v=int(r[2]) if len(r[2])<20000 else None
        out.append((j,r[1],v.bit_length() if v else 'big', (v+2)&(v+1)==0 if False else ((v+2)&(v+1))==0 if v else '', ))
print(out)
