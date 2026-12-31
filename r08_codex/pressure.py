from tight import *
def pressure():
    Z=[m for m in ts if not sl[m]]
    by={i:sum(1<<j for j,x in enumerate(Z) if x>>i&1) for i in co}
    def block(x):
        mask=0
        for i in bits(x): mask|=by[i]
        return [i for i in co if not x>>i&1 and not by[i]&~mask]
    c=Counter()
    for x in Z:
        sig=lambda y:tuple(Counter(co[i] for i in y)[j] for j in range(4))
        c[ts[x][0],sig(bits(x)),sig(block(x))]+=1
    print(c)
    for x in Z:
        if (x>>1)&1: print(ts[x],[divmod(i,16) for i in block(x)])
if __name__=='__main__':pressure()
