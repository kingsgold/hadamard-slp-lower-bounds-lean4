from dual import *
from time import monotonic
def resources(y):
    return sum(1<<i for i in bits(y) if co[i]!=3) | sum(1<<(256+k) for k,(x,i) in enumerate(blocks.items()) if (x&y==x) or (y>>i&1 and x&y))
def setup():
    V=sum(1<<i for i in co)
    U=resources(V)
    d={x:resources(x).bit_count()-3*s[0] for x,s in ts.items()}
    print('slack',Counter(d.values()))
    for i in (0,1):
        print(i,Counter(tuple(types(x)) for x in ts if d[x]==i))
    return U,d
def search(U,d,cap=20000):
    allowed=[x for x in ts if d[x]<=1]
    allowed.sort(key=lambda x:(d[x],-ts[x][0]))
    sets=[resources(x) for x in allowed]
    ban=[x|s for x,s in zip(allowed,sets)]
    slack=[d[x] for x in allowed]
    ci={i:sum(1<<j for j,x in enumerate(ban) if (x>>i)&1) for i in bits(U|sum(1<<i for i in co))}
    conflicts=[0]*len(allowed)
    for j,y in enumerate(ban):
        for i in bits(y):conflicts[j]|=ci[i]
    ids=sorted(bits(U),key=lambda i:ci[i].bit_count())
    nodes=0
    tight=(1<<slack.count(0))-1
    def rec(rem,pool,spare):
        nonlocal nodes
        nodes+=1
        if not rem:return []
        if not spare:pool&=tight
        min_count=10000
        for i in ids:
            if not rem>>i&1:continue
            choices=ci[i]&pool
            n=choices.bit_count()
            if n<min_count:
                min_count=n
                m=choices
                ix=i
                if n==0:break
        for j in bits(m):
            if nodes>=cap:return
            s=rec(rem^sets[j],pool&~conflicts[j],spare-slack[j])
            if s!=None:return s+[allowed[j]]
        if spare and nodes<cap:
            return rec(rem^(1<<ix),pool&~ci[ix],0)
    ans=rec(U,(1<<len(sets))-1,1)
    print(nodes,ans,flush=True)
if __name__=='__main__': search(*setup())
