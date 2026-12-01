import sys,collections
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
for fn in sys.argv[1:]:
    tk=open(fn,'rb').read().split()
    i=3 if tk[0]==b'C' else 0
    i+=2
    nL=int(tk[i]); L,i=runs(tk,i+1,nL)
    nR=int(tk[i]); R,i=runs(tk,i+1,nR)
    big=max(range(len(R)),key=lambda j: len(R[j][2]) if R[j][0]=='R' else 0)
    c=collections.Counter()
    for r in R[:big]:
        if r[0]=='R': c[(r[1], r[2].decode() if len(r[2])<4 else 'd%d'%len(r[2]))]+=1
        else: c[r[0]]+=1
    print(fn,'big',big,'n1^6',c[(1,'6')],'n1^7',c[(1,'7')],'n1^12',c[(1,'12')],'G',c['G'],'T',c['T'], sorted(((k,v) for k,v in c.items() if k[0]==0 and k[1].startswith('d')),key=lambda x:int(x[0][1][1:])))
