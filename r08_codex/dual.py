from tight import *
from fractions import Fraction as F

def marks(y):
    return [i for i in bits(y) if co[i]==3]
Z=[y for y in ts if sl[y]==0]
quad=[x for x in Z if ts[x][0]==3 and len(ts[x][3])==4]
blocks={x:next(i for i in co if co[i]==3 and all(x&y for y in Z if (y>>i)&1)) for x in quad}
# clique centred on a mark m containing all uses intersecting its blocker, plus the blocker
def types(y):
    return [sum(co[i]==j for i in bits(y)) for j in range(4)]+[sum((x&y==x) or (bool((y>>i)&1) and bool(x&y)) for x,i in blocks.items())]
def simplex(c,cons):
    n=len(c)
    a=len(cons)
    M=[[F(v[i]) for v,s in cons]+[F(i==j) for j in range(n)]+[F(c[i])] for i in range(n)]
    M.append([F(-s) for v,s in cons]+[F(0)]*(n+1))
    basis=list(range(a,a+n))
    while min(M[-1])<0:
        j=next(j for j,x in enumerate(M[-1]) if x<0)
        k=min((i for i in range(n) if M[i][j]>0),key=lambda i:(M[i][-1]/M[i][j],basis[i]))
        M[k]=[x/M[k][j] for x in M[k]]
        basis[k]=j
        for i in range(n+1):
            if i!=k: M[i]=[x-M[i][j]*y for x,y in zip(M[i],M[k])]
    return M[-1][a:-1],M[-1][-1],[(cons[k],M[i][-1]) for i,k in enumerate(basis) if k<a and M[i][-1]]
if __name__=="__main__":
    cons=sorted(set((tuple(types(x)),s[0]) for x,s in ts.items()))
    p,bd,sup=simplex([64,32,32,16,32],cons)
    print(p,bd,sup)
    print([v for v,s in cons if sum(i*j for i,j in zip(v,p))==s])
