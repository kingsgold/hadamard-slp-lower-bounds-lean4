from dual import *
def variants():
    for pair in [True,False]:
        # Reduce the blocking group to a subset of the 4 cells at its marked row/column
        for include in ((0,),(1,),(2,),(0,1),(0,2),(1,2),(0,1,2)):
            def shrink(x,i):
                return sum(1<<b for b in bits(x) if co[b] in include and (not pair or b//16==i//16 or b%16==i%16))
            yield [pair,include],[(shrink(x,i),i) for x,i in blocks.items()]
def cf(B,y):
    return sum((x&y==x) or (bool((y>>i)&1) and bool(x&y)) for x,i in B)
def calc():
    c=[64,32,32,16]
    profiles={y:types(y)[:-1] for y in ts}
    for desc,B in variants():
        if any(x==0 for x,i in B): continue
        for y in ts: profiles[y].append(cf(B,y))
        c.append(len(B))
        cons=sorted(set((tuple(v),ts[y][0]) for y,v in profiles.items()))
        p,bd,sup=simplex(c,cons)
        print(desc,bd,p)
        if not p[-1]:
            c.pop()
            for v in profiles.values(): v.pop()
    print(sup)
if __name__=="__main__":calc()
