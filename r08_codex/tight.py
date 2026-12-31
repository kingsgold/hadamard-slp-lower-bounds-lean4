from catalog import *
w=blocks()[0]
ts=catalog(w)
co=colors(w)
price={j:(2,1,1,2)[x] for j,x in co.items()}
def cost(m):return sum(price[i] for i in bits(m))
sl={x:cost(x)-4*t[0] for x,t in ts.items()}
def zero():
    opts={i:{x for x in ts if sl[x]==0 and (x>>i)&1} for i in co}
    u=sum(1<<i for i in opts)
    c=Counter()
    for i,o in opts.items():
        c[co[i],len(o)]+=1
    print(c)
    def dfs(m,d,verbose):
        if not m: return True
        real=lambda i:[x for x in opts[i] if x&m==x]
        i=min(bits(m),key=lambda i:len(real(i)))
        if verbose:print('  '*d,divmod(i,16),co[i],len(real(i)))
        for ix,x in enumerate(real(i)):
            if verbose and ix<2:print('  '*d,ts[x])
            if dfs(m^x,d+1,verbose and ix<2):return True
    dfs(u,0,True)
if __name__=='__main__': zero()
