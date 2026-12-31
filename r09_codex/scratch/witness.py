def cycle(t):
    return [[t[(j-i)%5] for j in range(5)] for i in range(5)]
def trans(m):
    return list(map(list,zip(*m)))
def ten(x,y):
    a=cycle(x)
    b=cycle(y)
    return [p+q for p,q in zip(a,b)]+[p+[-z for z in q] for p,q in zip(trans(b),trans(a))]
W=ten([1,1,-1,0,0],[1,0,1,0,0])
for i,r in enumerate(W):
    print(i,[(j,[x for x in range(10) if t[x]*r[x]==1],[x for x in range(10) if t[x]*r[x]==-1]) for j,t in enumerate(W) if j!=i and sum(abs(u*v) for u,v in zip(r,t))>=4])
V=ten([0,0,0,1,1],[0,1,0,-1,1])
for r in V: print(' '.join('+' if i==1 else '-' if i==-1 else '.' for i in r))
for i,r in enumerate(V):
    print(i,[(j,[x for x in range(10) if t[x]*r[x]==1],[x for x in range(10) if t[x]*r[x]==-1]) for j,t in enumerate(V) if j!=i and sum(abs(u*v) for u,v in zip(r,t))>=4])
