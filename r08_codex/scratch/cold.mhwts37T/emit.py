"""Produce a pure Init proof term. Each split is independently checked by the kernel."""
from cover import build,derive
from pathlib import Path
import json,sys
from collections import Counter
def branch_var(data):
    rows=data["rows"]
    records=data["records"]
    tree,stats=derive(data)
    def code(tree):
        i,choices=tree
        result=(i,)
        needed=rows[i]
        for j,child in reversed(choices):
            y,req=code(child)
            r=records[j]
            ids=r["tokens"]+r["marks"]+([176] if r["pen"] else [])
            kill=0
            picked=[]
            for a in sorted(ids,key=lambda k:-(rows[k]&req).bit_count()):
                mask=rows[a]^(1<<j)
                if mask&req:
                    picked.append(a)
                    req &= ~mask
                    kill |= mask
            assert not req>>j&1
            result=(j,picked,y,result)
            needed=(needed&~(1<<j))|req
        return result,needed
    expr,req=code(tree)
    assert req&~rows[177]==0
    return expr,stats

def split(rows,lo,hi):
    if lo+1==hi: return str(rows[lo])
    mid=(lo+hi)//2
    return f"(if i < {mid} then {split(rows,lo,mid)} else {split(rows,mid,hi)})"

def tree_str(t):
    if len(t)==1:return f"(.stop {t[0]})"
    j,ix,y,n=t
    return f"(.split {j} [{','.join(map(str,ix))}] {tree_str(y)} {tree_str(n)})"
def count(t):
    if len(t)==1:return 0
    return 1+count(t[2])+count(t[3])

def emit(data,expr):
    rows=data["rows"]
    def fill(t,ban):
        if len(t)==1:
            assert rows[t[0]]&~ban==0
            return
        j,ids,y,n=t
        b=ban
        for i in ids:
            assert rows[i]>>j&1
            b|=rows[i]^(1<<j)
        fill(y,b)
        fill(n,ban|(1<<j))
    fill(expr,rows[177])
    print("branches",count(expr))
    start='import Logic\nnamespace Cut\nset_option maxRecDepth 16384\nset_option maxHeartbeats 5000000\n'
    system=f"def net (i : Nat) : Nat :=\n  {split(rows,0,len(rows))}\n"
    Path('lean/Net.lean').write_text(start+system+'theorem nested : net 177 &&& net 176 = net 177 := by decide +kernel\nend Cut\n')
    mod=start.replace("import Logic","import Net")
    sample=expr[2]
    b=rows[177]
    for i in expr[1]:
        b|=rows[i]^(1<<expr[0])
    print("sample",count(sample))
    Path("lean/Trial.lean").write_text(mod+f"def probe : Proof :=\n  {tree_str(sample)}\ntheorem trial : verify net probe {b} = true := by decide +kernel\n#print axioms trial\nend Cut\n")
    Path("lean/Tree.lean").write_text(mod+f"noncomputable def cert : Proof :=\n  {tree_str(expr)}\ntheorem refute : verify net cert (net 177) = true := by decide +kernel\n#print axioms refute\nend Cut\n")
if __name__=="__main__":
    d=build()
    e,s=branch_var(d)
    emit(d,e)
    Path("cover.json").write_text(json.dumps(d,separators=(',',':'))+'\n')
