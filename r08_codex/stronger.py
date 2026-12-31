from dual import *
def check():
    cons={x:tuple(types(x)) for x in ts}
    by=defaultdict(list)
    for x,v in cons.items(): by[v,ts[x][0]].append(x)
    print(len(by))
    Q,i=next(iter(blocks.items()))
    print(ts[Q],i)
    def index(y):
        return tuple(j for j,k in enumerate(bits(Q)) if y>>k&1)
    print([divmod(k,16) for k in bits(Q)])
    print(Counter(index(y) for y in ts if y>>i&1 and y&Q))
    for t in range(2,8):
        c=[]
        for cells in combinations(bits(Q),t):
            S=sum(1<<j for j in cells)
            if all(y&S for y in ts if (y>>i)&1 and y&Q):
                c.append((sum((y&S==S and not y&Q==Q) for y in ts),index(S)))
        if c: print(t,sorted(c,reverse=True)[:5])
if __name__=='__main__':check()
