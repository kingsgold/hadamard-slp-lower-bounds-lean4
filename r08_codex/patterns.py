from geometry import *
def analyze(w):
    n=len(w)
    def agreements(z):
        return { (i,k,s):g for i,k in combinations(range(n),2) for s,g in enumerate(common(z[i],z[k])) if len(g)>=2 }
    row=agreements(w)
    col=agreements(list(zip(*w)))
    def cap(i,j,k):
        p,q=sorted([j,k])
        return len(col.get((p,q,int(w[i][p]!=w[i][q])),[]))
    mark=set((i,j) for i,r in enumerate(w) for j,x in enumerate(r) if x)
    for (i,k,s),cols in row.items():
        if len(cols)==4: mark.difference_update((r,j) for r in (i,k) for j in cols)
    print(n,'marks', sorted(mark))
    count=Counter()
    for (i,k,s),cols in row.items():
        count[len(cols),sum((r,j) in mark for r in (i,k) for j in cols),tuple(sorted(cap(i,a,b) for a,b in combinations(cols,2)))]+=1
        if i==0 and len(cols)>=3:
            print(i,k,s,cols,[(p,cap(i,*p)) for p in combinations(cols,2) if cap(i,*p)>2],[(r,j) for r in (i,k) for j in cols if (r,j) in mark])
    print(count)
if __name__=="__main__":
    for w in blocks(): analyze(w)
