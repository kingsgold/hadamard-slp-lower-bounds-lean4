exec(open('scratch/dp.py').read().split('dp=[[')[0])
for t in [1,2,3,4,5,10,20]:
    D={}
    def splits(w,k,b):
        for j in range(1,k):
            for d in range(b+1):
                if (w,j,d) in D and (w,k-j,b-d) in D: yield j,d
    for w in range(1,23):
        for k in range(1,23):
            for b in range(min(t,k,w)+1):
                if w==1: D[w,k,b]=0
                elif k<=cap(w)+b and (k==1 or w<=cap(k)+b):
                    D[w,k,b]=min([60+D[i,k,c]+D[w-i,k,b-c] for i in range(1,w) for c in range(1+b) if (i,k,c) in D and (w-i,k,b-c) in D],default=60000)
        if w==1: continue
        for k in range(1,23):
            if (w,k,0) in D:
                D[w,k,0]=[0,0,6,18,27,45,63,75,84,102,120,162,171,186,204,219,228,246,264,282,300,330,348][w]*k-odd(w,k)
        for b in range(t+1):
            for k in reversed(range(1,23)):
                if (w,k,b) not in D:continue
                for j,d in splits(w,k,b):
                    if b==0:continue
                    if d==b and b==0:
                        D[w,j,d]=min(D[w,j,d],D[w,k,b]*j//k)
                    elif d==b:
                        D[w,j,d]=min(D[w,j,d],D[w,k,b]-D[w,k-j,0])
        for k in reversed(range(1,23)):
            for b in range(min(t,k,w)+1):
                if (w,k,b) not in D:continue
                for j,d in sorted(splits(w,k,b),key=lambda x:-x[1]):
                    if b==0:continue
                    if d*2>=b:
                        D[w,j,d]=min(D[w,j,d],(D[w,k,b]-D[w,k-j,b-d]) if (2*j,2*d)!=(k,b) else D[w,k,b]//2)
        for k in range(1,23):
            for b in range(min(t,k,w)+1):
                if (w,k,b) not in D:continue
                for j,d in splits(w,k,b):
                    assert D[w,j,d]+D[w,k-j,b-d]<=D[w,k,b],(w,k,b,j,d)
    print(t,D[20,1,0],D[22,1,1])
    if t==2:
        for w in range(2,23):
            print(w,[[D[w,k,b] for k in range(max(b,1),23) if (w,k,b) in D] for b in range(t+1)])
