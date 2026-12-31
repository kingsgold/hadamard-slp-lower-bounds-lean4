from verify import target, require
from collections import Counter,defaultdict
from itertools import combinations

def cut(form=1):
    h=target("p36")
    def pairs(t):
        return [[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]][t]+[(2*x+2+s,36-2*x+s) for x in range(1,9) for s in range(2)]
    row,col=pairs(form),pairs(2-form)
    w=[]
    for i,k in row:
        for s in (1,-1):
            a=[]
            for j,l in col:
                b=h[i][j]+s*h[k][j]
                c=h[i][l]+s*h[k][l]
                require(abs(b)==abs(c),"parity")
                a.extend([(b+c)//4,(b-c)//4])
            w.append(a)
    return w,row,col

def indices():
    small=list(range(5,36,2))
    return small,[i for i in range(36) if i not in small]

def blocks(form=1):
    w,rs,cs=cut(form)
    return [[[w[i][j] for j in ix] for i in ix] for ix in indices()]

def common(a,b):
    return [tuple(j for j,(x,y) in enumerate(zip(a,b)) if x*y==s) for s in (1,-1)]

def profile(w):
    n=len(w)
    print(n)
    for r in w: print(''.join('.+-'[x] for x in r))
    for a in [w,list(zip(*w))]:
        for size in [2,3,4,5]:
            t=defaultdict(list)
            for i,r in enumerate(a):
                for j in combinations([k for k,x in enumerate(r) if x],size):
                    t[tuple((k+1)*r[k]*r[j[0]] for k in j)].append(i)
            print(size,Counter(len(y) for y in t.values() if len(y)>1))
        for i in range(min(2,n)):
            print(i,[(k,g) for k,r in enumerate(a) if k!=i for g in common(a[i],r) if len(g)>=3])

if __name__=="__main__":
    for w in blocks()+blocks(0)[1:]: profile(w)
