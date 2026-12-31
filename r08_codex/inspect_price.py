from catalog import *
def check(w):
    co=colors(w)
    prices=[2,1,1,2]
    def x(i,j): return prices[co[i*16+j]]
    def describe(i,j): return str(co[i*16+j])
    counts=Counter()
    for i,k in combinations(range(16),2):
        for g in common(w[i],w[k]):
            for a,b in combinations(g,2):
                others=[r for r in range(16) if r not in [i,k] and w[r][a]*w[r][b]==w[i][a]*w[i][b]]
                deficit=lambda r:4-x(r,a)-x(r,b)
                rem=4-sum(map(deficit,[i,k,*others]))
                assert rem>=0
                for c in g:
                    if c not in (a,b):
                        miss=4-x(i,c)-x(k,c)
                        code=(tuple(sorted(describe(i,v)+describe(k,v) for v in (a,b))),tuple(sorted(describe(i,c)+describe(k,c))),tuple(sorted(''.join(sorted(describe(r,v) for v in (a,b))) for r in others)))
                        if miss: counts[(miss,rem,code)]+=1
    print(counts)
if __name__=='__main__': check(blocks()[0])
