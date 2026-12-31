from fractions import Fraction as F
for n in [20,28,36]:
    m=n//4
    k=[0, n,2*m]+[max(i for i in range(1,m+1) if i*w<=n and (min(i,w)<=2 and max(i,w)<=2*m or i==1 or max(i,w)<=m-(min(i,w)>3))) for w in range(3,n+1)]
    best=[0,0]
    tree=['','x']
    for w in range(2,n+1):
        a,b=min((best[i]+best[w-i],i) for i in range(1,w))
        best.append(a+F(1,k[w]))
        tree.append('('+tree[b]+tree[w-b]+')')
    print(n,k, best[n]*n,tree[-1])
