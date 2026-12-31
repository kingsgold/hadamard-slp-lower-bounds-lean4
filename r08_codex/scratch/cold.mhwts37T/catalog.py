"""All maximal shared subtrees for pairs of users, including transposes."""
from geometry import *
from collections import defaultdict
def catalog(w):
    n=len(w)
    out={}
    for tr,u in enumerate((w,list(zip(*w)))):
        def pos(a,b):
            return 1 << (n*b+a if tr else n*a+b)
        def rect(rr,cc):
            return sum(pos(a,b) for a in rr for b in cc)
        for i,k in combinations(range(n),2):
            for g in common(u[i],u[k]):
                for size in range(2,len(g)+1):
                    for j in combinations(g,size):
                        choices=[None]
                        for a,b in combinations(j,2):
                            for t in range(n):
                                if t not in (i,k) and u[t][a]*u[t][b]==u[i][a]*u[i][b]:
                                    choices.append((t,a,b))
                        for cnt in range(3):
                            for ext in combinations(choices[1:],cnt):
                                if len({v for e in ext for v in e[1:]})!=cnt*2: continue
                                mask=rect((i,k),j)
                                for t,a,b in ext: mask|=pos(t,a)|pos(t,b)
                                score=size-1+cnt
                                if mask not in out or score>out[mask][0]:
                                    out[mask]=(score,tr,(i,k),j,ext)
    return out
def bits(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b
def colors(w):
    mark={(i,j) for i,r in enumerate(w) for j,x in enumerate(r) if x}
    for i,k in combinations(range(len(w)),2):
        for g in common(w[i],w[k]):
            if len(g)==4: mark.difference_update((a,b) for a in (i,k) for b in g)
    c={i*len(w)+j:3 if (i,j) in mark else 0 for i,r in enumerate(w) for j,x in enumerate(r) if x}
    for i,k in combinations(range(len(w)),2):
        for g in common(w[i],w[k]):
            if len(g)==2 and sum((a,b) in mark for a in (i,k) for b in g)==2:
                for a in (i,k):
                    for b in g:
                        if (a,b) not in mark: c[a*len(w)+b]=2
    for i,k in combinations(range(len(w)),2):
        for g in common(w[i],w[k]):
            if len(g)==4:
                for j in g:
                    if c[16*i+j]==2: c[16*k+j]=1
                    if c[16*k+j]==2: c[16*i+j]=1
    return c
if __name__=='__main__':
    w=blocks()[0]
    t=catalog(w)
    co=colors(w)
    print('colors',Counter(co.values()))
    for i in range(16): print(''.join(str(co.get(i*16+j,'.')) for j in range(16)))
    d=Counter((tuple(Counter(co[b] for b in bits(m))[k] for k in range(4)),s[0]) for m,s in t.items())
    print(len(t),d)
    for x,a in t.items():
        if x&1<<1 and a[0]>=4: print(a,[(divmod(b,16),co[b]) for b in bits(x)])
