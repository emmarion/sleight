import sys,re
sys.set_int_max_str_digits(0)
for fn in sys.argv[1:]:
    tk=open(fn,'rb').read().split()
    # quick scan: zero-runs with 2300-2400+ digit lengths are counted; positions by token index
    i=3 if tk[0]==b'C' else 0
    exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
    i+=2; nL=int(tk[i]); L,i=runs(tk,i+1,nL); nR=int(tk[i]); R,i=runs(tk,i+1,nR)
    ks=[]
    for j,r in enumerate(R):
        if r[0]=='R' and r[1]==0 and 2368<=len(r[2])<=9000:
            b=int(r[2]).bit_length()
            if b>=7870 and (b-7870)%4==0: ks.append((b-7870)//4)
        if r[0]=='R' and len(r[2])>600000: break
    print(fn,'nL',nL,'nR',nR,'words',len(ks),'kmax',max(ks) if ks else None)
