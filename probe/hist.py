import sys,collections
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
i+=2
nL=int(tk[i]); L,i=runs(tk,i+1,nL)
nR=int(tk[i]); R,i=runs(tk,i+1,nR)
# group consecutive zero-runs of similar digit length (>=20)
segs=[]
for j,r in enumerate(R[:60300]):
    if r[0]=='R' and r[1]==0 and len(r[2])>=20:
        d=len(r[2])
        if segs and abs(segs[-1][1]-d)<=2 : segs[-1][2]+=1
        else: segs.append([j,d,1])
    elif r[0]!='R': segs.append([j,r[0]+str(r[1:3]),1])
print(segs)
