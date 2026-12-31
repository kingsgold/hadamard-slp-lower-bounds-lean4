"""Independent local examples for the order-20 theorem, without a historical target file."""
import json
from pathlib import Path

def block(a,b):
    def circulant(x):
        return [[x[(j-i)%5] for j in range(5)] for i in range(5)]
    x,y=circulant(a),circulant(b)
    return [u+v for u,v in zip(x,y)]+[list(u)+[-e for e in v] for u,v in zip(zip(*y),zip(*x))]

def make():
    plus=block([1,1,-1,0,0],[1,0,1,0,0])
    minus=block([0,0,0,1,1],[0,1,0,-1,1])
    target=[[plus[i%10][j%10]+(-1)**(i//10+j//10)*minus[i%10][j%10] for j in range(20)] for i in range(20)]
    gates=[]
    def emit(a,b,s=1):
        gates.append([a,'+' if s==1 else '-',b])
        return len(gates)+19
    def middle(lines,m):
        pairs={}
        out=[]
        for row in m:
            parts=[]
            for i,(a,b) in enumerate(zip(row[:5],row[5:])):
                if a and b:
                    if (i,a*b) not in pairs:
                        pairs[i,a*b]=emit(lines[i],lines[i+5],a*b)
                    parts.append((a,pairs[i,a*b]))
                elif a or b:
                    parts.append((a or b,lines[i if a else i+5]))
            parts.sort(reverse=True)
            (s,x),(r,y),(p,z)=parts
            if s!=1: raise ValueError(row)
            out.append(emit(emit(x,y,r),z,p))
        return out
    p=[emit(i,i+10) for i in range(10)]
    q=[emit(i,i+10,-1) for i in range(10)]
    u=middle(p,plus)
    v=middle(q,minus)
    out=[emit(a,b,s) for s in (1,-1) for a,b in zip(u,v)]
    examples={}
    for n in (0,1,2):
        if n:
            i=n-1
            out[i]=emit(emit(out[i],i),i,-1)
        examples[f'h20_{len(gates)}.json']={'matrix':target,'gates':gates.copy(),'outputs':out.copy()}
    return examples

def verify(obj,n):
    regs=[[int(j==i) for j in range(20)] for i in range(20)]
    for a,op,b in obj['gates']:
        if op not in ('+','-') or not 0<=a<len(regs) or not 0<=b<len(regs):
            raise ValueError('gate')
        regs.append([(x+y if op=='+' else x-y) for x,y in zip(regs[a],regs[b])])
    if len(regs)!=20+n or [regs[i] for i in obj['outputs']]!=obj['matrix']:
        raise ValueError('matrix')
    for i,row in enumerate(obj['matrix']):
        if any(abs(x)!=1 for x in row): raise ValueError('sign')
        for j,other in enumerate(obj['matrix']):
            if sum(x*y for x,y in zip(row,other))!=20*(i==j): raise ValueError('gram')

if __name__=='__main__':
    for name,obj in make().items():
        verify(obj,int(name[4:7]))
        Path(name).write_text(json.dumps(obj,indent=None)+'\n')
        print(name,len(obj['gates']))
