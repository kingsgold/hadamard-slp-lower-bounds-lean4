"""Exact, forward, integer coefficient vectors. No dependencies on prior verifiers."""
import json,sys,zlib
from pathlib import Path
from copy import deepcopy

BASE=Path(__file__).resolve().parent.parent
HISTORY={
    "r07_codex/slp/p36_248_d6.json":("p36",248,6),
    "r04_pi/slp/p36_cells.json":("p36",252,6),
    "r05_codex/slp/w28_178_d6.json":("w28",178,6),
    "r05_codex/slp/w28_180_d5.json":("w28",180,5),
    "r03_pi/slp/f100.json":("will20",100,5),
    "r03_pi/slp/t100.json":("will20t",100,5),
}
SOURCES=list(HISTORY)+["r03_pi/dao20.txt","r04_pi/dao28.txt","r06_codex/BOUND.md","r06_codex/STATUS.md","r07_codex/METHOD.md","r07_codex/STATUS.md","r07_codex/lead_audit/audit_r07_codex.json"]

def snapshot():
    def measure(p):
        st=p.stat()
        return [st.st_size,st.st_mtime_ns,st.st_ctime_ns,zlib.crc32(p.read_bytes())]
    return {nm:measure(BASE/nm) for nm in SOURCES}

def require(ok,msg):
    if not ok: raise ValueError(msg)

def load(path):
    def unique(pairs):
        require(len(pairs)==len(dict(pairs)),"duplicate key")
        return dict(pairs)
    return json.loads(path.read_bytes(),object_pairs_hook=unique)

def target(name):
    if name=="p36":
        squares={x*x%17 for x in range(1,17)}
        def entry(i,j):
            a,s=divmod(i,2)
            b,t=divmod(j,2)
            if a==b: return -1 if s or t else 1
            c=1 if a*b==0 or (a-b)%17 in squares else -1
            return -c if s*t else c
        return [[entry(i,j) for j in range(36)] for i in range(36)]
    p=BASE/("r04_pi/dao28.txt" if name=="w28" else "r03_pi/dao20.txt")
    m=[[{"+":1,"-":-1}[x] for x in line] for line in p.read_text().splitlines()]
    return list(map(list,zip(*m,strict=True))) if name=="will20t" else m

def check(d,name):
    m=target(name)
    n=len(m)
    require(set(d)=={"target","ops","cost","outputs"} and d["target"]==name,"schema")
    ops,out,c=d["ops"],d["outputs"],d["cost"]
    require(type(ops)==type(out)==list and len(out)==n,"size")
    lines=[[int(i==j) for i in range(n)] for j in range(n)]
    levels=[0]*n
    leaves=[1]*n
    seen=set()
    def wire(i):
        require(type(i)==int and 0<=i<len(lines),"address")
        seen.add(i)
    adds=0
    for g in ops:
        require(type(g)==list and len(g)==3 and g[0] in ("+","-"),"gate")
        op,a,b=g
        wire(a)
        wire(b)
        adds+=op=="+"
        sg=1 if op=="+" else -1
        lines.append([x+sg*y for x,y in zip(lines[a],lines[b],strict=True)])
        levels.append(max(levels[a],levels[b])+1)
        leaves.append(leaves[a]+leaves[b])
    for i in out: wire(i)
    require(len(lines)==len(seen),"dead")
    require(c==dict(A=len(ops),M=0,depth=max(levels)) and all(type(x)==int for x in c.values()),"cost")
    require([lines[i] for i in out]==m,"matrix")
    return dict(**c,plus=adds,minus=len(ops)-adds,entries=n*n,extra_pairs=(sum(leaves[i] for i in out)-n*n)//2)

def damage(d,name):
    kinds=["matrix","matrix","address","address","address","gate","cost","cost","schema","size"]
    for i,kind in enumerate(kinds):
        q=deepcopy(d)
        ops,out,c=q["ops"],q["outputs"],q["cost"]
        if i==0: ops[-1][0]={"+":"-","-":"+"}[ops[-1][0]]
        if i==1: out[1],out[2]=out[2],out[1]
        if i==2: ops[0][1]=len(out)
        if i==3: ops[1][2]=-1
        if i==4: out[0]=True
        if i==5: ops[2][0]="*"
        if i==6: c["A"]-=1
        if i==7: c["depth"]-=1
        if i==8: q["negate"]=1
        if i==9: out.pop()
        try: check(q,name)
        except ValueError as e: require(str(e)==kind,(str(e),kind))
        else: raise RuntimeError(("accepted",kind))
    return len(kinds)

def run():
    require(snapshot()==load(Path("inputs.json")),"protected inputs")
    results={}
    controls=0
    for f,(tag,count,dep) in HISTORY.items():
        d=load(BASE/f)
        r=check(d,tag)
        require((r["A"],r["depth"])==(count,dep),"baseline")
        controls+=damage(d,tag)
        results[f]=r
    return dict(matrices=results,rejections=controls,frozen=len(SOURCES))
if __name__=="__main__":
    if sys.argv[1:]==["freeze"]:
        with open("inputs.json","x") as stream: print(json.dumps(snapshot(),indent=2),file=stream)
    print(json.dumps(run()))
