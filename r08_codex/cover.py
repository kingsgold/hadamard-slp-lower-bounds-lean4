"""Generate the resource incidence and a branching refutation for the 16-block."""
from catalog import *
from collections import Counter
def build():
    w=blocks()[0]
    table=catalog(w)
    mark=sorted(i for i,c in colors(w).items() if c==3)
    quads=sorted(x for x,t in table.items() if len(t[3])==4 and not t[4])
    def anchor(q):
        s,tr,(i,k),g,_=table[q]
        # For each quad, one associated marked position.
        choices=[x for x in mark if (x%16 if tr else x//16) in (i,k)]
        # Choose a mark whose tight tiles all conflict with this quad.
        for x in choices:
            if all((x not in S or y&q) for y,S in tight): return x
        raise ValueError("anchor")
    colors_map=colors(w)
    tight=[(y,set(bits(y))) for y,t in table.items() if sum((2,1,1,2)[colors_map[b]] for b in bits(y))==4*t[0]]
    groups=[(x,anchor(x)) for x in quads]
    ordinary=sorted(set(colors_map)-set(mark))
    def tokens(y):
        return [k for k,i in enumerate(ordinary) if y>>i&1]+[128+k for k,(q,i) in enumerate(groups) if y&q==q or (y>>i&1 and y&q)]
    assert len(ordinary)==128 and len(groups)==32 and len(mark)==16
    records=[]
    for y,t in sorted(table.items()):
        tok=tokens(y)
        pen=len(tok)-3*t[0]
        assert 0<=pen<=3
        records.append(dict(mask=y,save=t[0],tokens=tok,marks=[160+i for i,j in enumerate(mark) if y>>j&1],pen=pen))
    for i in range(160): records.append(dict(mask=0,save=0,tokens=[i],marks=[],pen=1))
    rows=[0]*179
    for j,r in enumerate(records):
        for i in r["tokens"]+r["marks"]+[176+i for i in range(r["pen"])]:
            rows[i]|=1<<j
    return dict(rows=rows,records=records,groups=groups,ordinary=ordinary,mark=mark)

def derive(data):
    rows=data["rows"]
    tags=[x["tokens"]+x["marks"]+([176] if x["pen"] else []) for x in data["records"]]
    ban=[]
    for j,idx in enumerate(tags):
        u=0
        for i in idx: u|=rows[i]
        ban.append(u^(1<<j))
    nodes=Counter()
    seq=list(range(160))
    seq.sort(key=lambda i:(rows[i].bit_count(),i))
    def walk(opened,used,depth):
        best=None
        for i in seq:
            if used>>i&1:continue
            mask=opened&rows[i]
            n=mask.bit_count()
            if best is None or n<best[0]:
                best=n,i,mask
                if n==0:break
        if best==None:raise ValueError("solution")
        n,i,m=best
        nodes[n]+=1
        return (i,[(j,walk(opened&~ban[j],used|sum(1<<t for t in tags[j]),depth+1)) for j in bits(m)])
    proof=walk(((1<<len(tags))-1)^rows[177],0,0)
    return proof,nodes

if __name__=='__main__':
    data=build()
    proof,n=derive(data)
    print(len(data["records"]),sum(n.values()),n,proof[0])
