from catalog import *
def diagnostics(w,pr):
    n=len(w)
    def users(i,a,b):
        return [k for k,r in enumerate(w) if r[a]*r[b]==w[i][a]*w[i][b]]
    stats=Counter()
    for i,k in combinations(range(n),2):
        for g in common(w[i],w[k]):
            if len(g)<2: continue
            z=sum(2-pr[r*n+a] for a in g for r in (i,k))
            ext=[]
            for a,b in combinations(g,2):
                u=users(i,a,b)
                orig=[4-pr[n*r+a]-pr[n*r+b] for r in u]
                assert sum(orig)<=4
                excess=sum(4-pr[n*r+a]-pr[n*r+b] for r in u if r not in (i,k))
                ext.append((a,b,excess))
                if len(u)==4: assert sum(orig)==4
            best=max(t[2] for t in ext)
            for a,b,x in ext:
                for c,d,y in ext:
                    if len({a,b,c,d})==4: best=max(best,x+y)
            stats[len(g),z,best,sum(t[2] for t in ext),tuple(sorted(t[2] for t in ext))]+=1
    print(stats)
if __name__=='__main__':
    w=blocks()[0]
    for p in ([2,2,0,2],[2,1,1,2]): diagnostics(w,{i:p[j] for i,j in colors(w).items()})
