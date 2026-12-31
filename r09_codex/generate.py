"""Build a finite potential for signed path rectangles. No floating point."""
import json
from pathlib import Path

def cap(w):
    if w >= 11:
        return 1
    if w >= 6:
        return 2
    return {2:10,3:5,4:4,5:3}[w]

def build():
    clean = [0, 0]
    credit = {}
    for w in range(1,23):
        if w>1:
            clean.append(min((60 + credit[a,k,0] + credit[w-a,k,0] + 3*(w==5 and k%2))//k
                             for k in range(1,cap(w)+1) for a in range(1,w)))
        for k in range(1,13):
            for b in range(min(2,k,w)+1):
                if w==1:
                    credit[w,k,b]=0
                elif k<=cap(w)+b and (k==1 or w<=cap(k)+b):
                    if b==0:
                        credit[w,k,b]=clean[w]*k - 3*(w==5 and k%2)
                    else:
                        credit[w,k,b]=min(60+credit[a,k,e]+credit[w-a,k,b-e]
                            for a in range(1,w) for e in range(b+1)
                            if (a,k,e) in credit and (w-a,k,b-e) in credit)
        if w==1:
            continue
        for b in (1,2):
            for k in range(12,0,-1):
                if (w,k,b) not in credit:
                    continue
                for i in range(1,k):
                    if (w,i,b) in credit and (w,k-i,0) in credit:
                        credit[w,i,b]=min(credit[w,i,b],credit[w,k,b]-credit[w,k-i,0])
        for k in range(12,0,-1):
            for b in (1,2):
                if (w,k,b) not in credit:
                    continue
                for i in range(1,k):
                    for e in range(b,0,-1):
                        if (w,i,e) in credit and (w,k-i,b-e) in credit:
                            bound=credit[w,k,b]//2 if (2*i,2*e)==(k,b) else credit[w,k,b]-credit[w,k-i,b-e]
                            credit[w,i,e]=min(credit[w,i,e],bound)
    return credit

def sources():
    table=build()
    rows=[]
    for w in range(2,23):
        for b in range(3):
            row=[table.get((w,k,b),0) for k in range(1,13)]
            if any(row):
                if not all(0<=v<1024 for v in row): raise ValueError(row)
                rows.append(f'  | {w}, {b} => '+str(sum(v<<(10*i) for i,v in enumerate(row))))
    return {'prices.json': json.dumps([list(key)+[v] for key,v in sorted(table.items())],indent=None)+'\n',
            'lean/Prices.lean':'''import Init
namespace H20
-- Twelve 10-bit entries in increasing multiplicity, least significant first.
def packed : Nat → Nat → Nat
'''+'\n'.join(rows)+'''
  | _, _ => 0
def price (w k b : Nat) := (packed w b >>> (10*(k-1))) &&& 1023
end H20
'''}

if __name__=='__main__':
    for path,src in sources().items():
        Path(path).write_text(src)
    print(len(build()),build()[20,1,0],build()[22,1,1])
