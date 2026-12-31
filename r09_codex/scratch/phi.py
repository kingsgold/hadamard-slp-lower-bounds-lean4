from fractions import Fraction as Q
def cap(w):
    return 10 if w==2 else 5 if w==3 else 4 if w==4 else 3 if w==5 else 2 if w<=10 else 1
def solve(t):
    D={}
    def price(w,k,b):
        a=[(60+D[i,k,c]+D[w-i,k,b-c],i,c) for i in range(1,w) for c in range(1+b) if c<=i and b-c<=w-i]
        return min(a)
    for w in range(1,23):
        for k in range(1,13+t):
            for b in range(min(t,k,w)+1):
                if w==1:
                    D[w,k,b]=0
                elif k>cap(w)+b or (k>1 and w>cap(k)+b): D[w,k,b]=None
                else: D[w,k,b]=100000
    for w in range(2,23):
        for k in range(1,13+t):
            for b in range(min(t,k,w)+1):
                if D[w,k,b]==None: continue
                u=min([60+D[i,k,c]+D[w-i,k,b-c] for i in range(1,w) for c in range(1+b) if D.get((i,k,c))!=None and D.get((w-i,k,b-c))!=None],default=100000)
                D[w,k,b]=u
        for k in reversed(range(1,13+t)):
            for b in range(min(t,k,w)+1):
                if D[w,k,b]==None: continue
                for j in range(1,k):
                    for c in range(1+b):
                        if D.get((w,j,c))!=None and D.get((w,k-j,b-c))!=None:
                            if c==0: D[w,j,c]=min(D[w,j,c],D[w,k,b]*j//k if b==0 else D[w,j,c])
                            else: D[w,j,c]=min(D[w,j,c],D[w,k,b]-D[w,k-j,b-c])
    return D
for t in range(1,4):
    D=solve(t)
    for w in range(2,23):
        print(w,[[D[w,k,b] for k in range(max(b,1),13+t) if D.get((w,k,b))!=None] for b in range(t+1)])
