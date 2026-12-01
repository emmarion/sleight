import sys
sys.set_int_max_str_digits(0)
exec(open(sys.path[0]+'/span.py').read().split("tk=open")[0])
tk=open(sys.argv[1],'rb').read().split()
i=3 if tk[0]==b'C' else 0
i+=2; nL=int(tk[i]); L,i=runs(tk,i+1,nL); nR=int(tk[i]); R,i=runs(tk,i+1,nR)
ks=set()
for side in (L,R):
    for r in side:
        if r[0]=='R' and r[1]==0 and 2368<=len(r[2])<=9000:
            b=int(r[2]).bit_length()
            if b>=7870 and (b-7870)%4==0: ks.add((b-7870)//4)
print('distinct k',len(ks),'max',max(ks), 'missing', [k for k in range(max(ks)+1) if k not in ks][:10])
