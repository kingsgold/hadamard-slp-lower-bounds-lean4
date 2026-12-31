"""Stand-alone reverse evaluator and geometric audit. Standard library only."""
from pathlib import Path
import sys,json,re
from itertools import combinations
from collections import Counter,defaultdict
from copy import deepcopy

ROOT=Path(__file__).resolve().parent.parent
def ensure(test,why):
    if not test: raise ValueError(why)
def decode(file):
    def obj(items):
        ensure(len(items)==len(dict(items)),"duplicate")
        return dict(items)
    return json.loads(Path(file).read_text(),object_pairs_hook=obj)
def transpose(m):return list(map(list,zip(*m,strict=True)))
def gram(m):
    n=len(m)
    ensure(all(len(r)==n for r in m) and
           all(sum(x*y for x,y in zip(r,s))==(n if i==k else 0)
               for i,r in enumerate(m) for k,s in enumerate(m)),"Gram")

def paley():
    M=[]
    for x in range(-1,17):
        for u in range(2):
            row=[]
            for y in range(-1,17):
                q=1 if min(x,y)<0 or pow(y-x,8,17)==1 else -1
                for v in range(2):
                    row.append(((1,-1),(-1,-1))[u][v] if x==y else q*((1,1),(1,-1))[u][v])
            M.append(row)
    return M

def check(program,H,tag,cost,d):
    n=len(H)
    ensure(type(program)==dict and sorted(program)==["cost","ops","outputs","target"] and program["target"]==tag,"schema")
    gates=program["ops"]
    out=program["outputs"]
    ensure(type(gates)==list and type(out)==list and len(out)==n,"length")
    for idx,gate in enumerate(gates,n):
        ensure(type(gate)==list and len(gate)==3 and gate[0] in ("+","-"),"instruction")
        ensure(all(type(p)==int and 0<=p<idx for p in gate[1:]),"wire")
    ensure(all(type(t)==int and 0<=t<n+len(gates) for t in out),"output")
    visited=set()
    levels=0
    leaves=0
    for y,row in zip(out,H,strict=True):
        q=[(y,1,0)]
        coeff=[0]*n
        while q:
            t,s,h=q.pop()
            visited.add(t)
            if t<n:
                coeff[t]+=s
                leaves+=1
                levels=max(h,levels)
            else:
                op,a,b=gates[t-n]
                q.extend([(a,s,h+1),(b,-s if op=="-" else s,h+1)])
        ensure(coeff==row,"coefficient")
    ensure(visited==set(range(n+len(gates))),"liveness")
    c=program["cost"]
    ensure(c=={"M":0,"A":len(gates),"depth":levels} and all(type(x)==int for x in c.values())
           and (cost,d)==(len(gates),levels),"charge")
    sub=sum(g[0]=="-" for g in gates)
    return dict(A=len(gates),M=0,depth=levels,plus=cost-sub,minus=sub,entries=n*n,extra_pairs=(leaves-n*n)//2)

def rejected(fn,expected):
    try: fn()
    except ValueError as e:
        ensure(str(e)==expected,("unexpected failure",e,expected))
        return
    raise RuntimeError(("mutation accepted",expected))

def regress():
    info={}
    nr=0
    for path,tag,dim,g,d in [
        ("r03_pi/slp/f100","will20",20,100,5),("r03_pi/slp/t100","will20t",20,100,5),
        ("r04_pi/slp/p36_cells","p36",36,252,6),("r05_codex/slp/w28_178_d6","w28",28,178,6),
        ("r05_codex/slp/w28_180_d5","w28",28,180,5),("r07_codex/slp/p36_248_d6","p36",36,248,6)]:
        if dim==36:H=paley()
        else:
            rows=(ROOT/("r03_pi/dao20.txt" if dim==20 else "r04_pi/dao28.txt")).read_text().splitlines()
            H=[[1 if x=="+" else -1 for x in line] for line in rows]
            ensure(all(set(line)<={"+","-"} for line in rows),"characters")
            if tag=="will20t":H=transpose(H)
        gram(H)
        ensure(len(H)==dim,"dimension")
        key=path+".json"
        p=decode(ROOT/key)
        info[key]=check(p,H,tag,g,d)
        for i,label in enumerate(["schema","coefficient","coefficient","wire","wire","wire","output","instruction","charge","charge","charge","length"]):
            q=deepcopy(p)
            ops,ys,c=q["ops"],q["outputs"],q["cost"]
            if i==0: q["scale"]=1
            if i==1: ops[0][0]="-" if ops[0][0]=="+" else "+"
            if i==2: ys[0],ys[-1]=ys[-1],ys[0]
            if i==3: ops[0][2]=dim
            if i==4: ops[2][1]=False
            if i==5: ops[-1][2]=-1
            if i==6: ys[1]=g+dim
            if i==7: ops[-1].append("flip")
            if i==8: c["M"]=False
            if i==9: c["depth"]-=1
            if i==10: c["A"]-=1
            if i==11: ys.pop()
            rejected(lambda:check(q,H,tag,g,d),label)
            nr+=1
    return info,nr

def geometry():
    h=paley()
    pairs=[(0,2),(1,3)]+[(i,38-i+2*(i&1)) for i in range(4,20)]
    ensure(sorted(v for t in pairs for v in t)==list(range(36)),"matching")
    F=[[1,1],[1,-1]]
    W=[[0]*36 for _ in h]
    for i,A in enumerate(pairs):
        for j,B in enumerate(pairs):
            for x in range(2):
                for y in range(2):
                    q=sum(h[a][b]*F[x][r]*F[y][c] for r,a in enumerate(A) for c,b in enumerate(B))
                    ensure(q in (-4,0,4),"unit")
                    W[2*i+x][2*j+y]=q//4
            for u,a in enumerate(A):
                for v,b in enumerate(B):
                    ensure(sum(F[u][s]*F[v][t]*W[2*i+s][2*j+t] for s in range(2) for t in range(2))==h[a][b],"inverse")
    I=list(range(5,36,2))
    J=list(range(4))+list(range(4,36,2))
    ensure(all(W[i][j]==W[j][i]==0 for i in I for j in J),"cross")
    return pairs,W,I,J

def all_tiles(w):
    # Generate each 2 x q rectangle by enumerating all row subsets for each
    # signed column subset. Then join a disjoint pair with an external row.
    n=len(w)
    ensure(w==transpose(w) and all(sum(map(abs,r))==9 for r in w),"geometry")
    tables={}
    for size in (2,3,4,5):
        use=defaultdict(set)
        for r,line in enumerate(w):
            for js in combinations([i for i,x in enumerate(line) if x],size):
                use[tuple((j+1)*line[j]*line[js[0]] for j in js)].add(r)
        tables[size]={c:rr for c,rr in use.items() if len(rr)>1}
    ensure(not tables[5] and all(len(v)==2 for t in [3,4] for v in tables[t].values()),"large rank-one rectangle")
    ensure(max(len(r) for r in tables[2].values())<=4,"large pair")
    known={}
    def add(S,value):
        for T in (S,{(j,i) for i,j in S}):
            m=sum(1<<(i*n+j) for i,j in T)
            if m in known:ensure(value==known[m],"ambiguous value")
            known[m]=value
    for q in (2,3,4):
        for key,users in tables[q].items():
            for i,k in combinations(sorted(users),2):
                base={(r,abs(j)-1) for r in (i,k) for j in key}
                add(base,q-1)
                if q==2:continue
                ends=[]
                for a,b in combinations(key,2):
                    code=(abs(a),b if a>0 else -b)
                    more=tables[2][code]-{i,k}
                    if n==20:ensure(not more,"W20 attachment")
                    if q==4:ensure(len(more)<2,"four-by-four crossing")
                    for l in more:ends.append({(l,abs(a)-1),(l,abs(b)-1)})
                for E in ends:add(base|E,q)
                for E,G in combinations(ends,2):
                    if {c for r,c in E}.isdisjoint(c for r,c in G):
                        add(base|E|G,q+1)
    if n==20:
        marks=[0,3,2,1,4,5,6,7,9,8,10,11,13,12,15,14,17,16,18,19]
        ensure(all(w[i][j] and marks[j]==i for i,j in enumerate(marks)),"marks")
        for m,c in known.items():
            if c>=2:ensure(all(not(m>>(20*i+j)&1) for i,j in enumerate(marks)),"marked triple")
    return known

def validate(data,tiles,w):
    base={16*i+j for i,r in enumerate(w) for j,x in enumerate(r) if x}
    marks=data["mark"]
    normal=data["ordinary"]
    groups=data["groups"]
    ensure(len(marks)==16 and len(normal)==128 and set(normal+marks)==base and len(groups)==32,"partition")
    ensure(all(a in marks and b in tiles and tiles[b]==3 and b.bit_count()==8 for b,a in groups),"group")
    rec=data["records"]
    ensure(len(rec)==len(tiles)+160 and [r["mask"] for r in rec]==sorted(tiles)+[0]*160,"catalog")
    masks=[0]*179
    for t,r in enumerate(rec):
        m=r["mask"]
        occ={b for b in base if m>>b&1}
        tok=[j for j,b in enumerate(normal) if b in occ]
        touched=[160+j for j,b in enumerate(marks) if b in occ]
        for j,(q,a) in enumerate(groups,128):
            if q|m==m or (a in occ and q&m):tok.append(j)
        if not m:tok=[t-len(tiles)]
        save=tiles.get(m,0)
        debt=len(tok)-3*save
        ensure(0<=debt<=3 and r==dict(mask=m,tokens=tok,marks=touched,save=save,pen=debt),"pricing")
        for x in tok+touched+list(range(176,176+debt)):masks[x]|=1<<t
    ensure(data["rows"]==masks,"incidence")
    return masks

def parse_tree(rows,net,proof):
    # Parse the actual Lean data rather than a serialized search transcript.
    s=net.split("def net (i : Nat) : Nat :=")[1].split("theorem nested")[0]
    toks=iter(re.findall(r"\(|\)|\w+|<",s))
    def parse():
        t=next(toks)
        if t.isdigit():return [int(t)]*179
        ensure([t,next(toks),next(toks),next(toks)]==["(","if","i","<"],"net syntax")
        p=int(next(toks))
        ensure(next(toks)=="then","then")
        a=parse()
        ensure(next(toks)=="else","else")
        b=parse()
        ensure(next(toks)==")","close")
        return a[:p]+b[p:]
    ensure(parse()==rows and next(toks,None)==None,"Lean incidence")
    ensure(rows[177]&~rows[176]==0,"penalty masks")
    body=proof.split("def cert : Proof :=")[1].split("theorem refute")[0]
    tokens=iter(re.findall(r"split|stop|\d+|\[|\]",body))
    stats=Counter()
    def walk(avail,depth):
        op=next(tokens)
        v=int(next(tokens))
        stats[op]+=1
        stats["depth"]=max(stats["depth"],depth)
        if op=="stop":
            ensure(0<=v<160 and rows[v]&avail==0,"open leaf")
            return
        ensure(op=="split" and next(tokens)=="[","branch")
        kill=0
        while (z:=next(tokens))!="]":
            i=int(z)
            ensure(i<177 and rows[i]>>v&1,"bad implication")
            kill|=rows[i]
        walk(avail&(~kill|(1<<v)),depth+1)
        walk(avail&~(1<<v),depth+1)
    walk(((1<<1216)-1)&~rows[177],0)
    ensure(next(tokens,None)==None,"tail")
    return dict(stats)

def expand(p,W,pairs,index,T):
    # Recover connected components of shared gates from the physical graph.
    n=len(index)
    ops=p["ops"]
    out=p["outputs"]
    for i,(a,b) in enumerate(pairs):
        ensure(ops[2*i:2*i+2]==[["+",a,b],["-",a,b]],"input stage")
    roots=[]
    for a,b in pairs:
        x,y=[ops[out[j]-36] for j in (a,b)]
        ensure({x[0],y[0]}=={"+","-"} and x[1:]==y[1:],"output stage")
        roots.extend([(x[1],1),(x[2],1 if x[0]=="+" else -1)])
    users=defaultdict(set)
    used={}
    def visit(r,id,sg,line):
        if id<72:
            ensure(id-36 in index,"block input")
            j=index.index(id-36)
            ensure(not line[j],"cancellation")
            line[j]=sg
            return {j}
        ensure(id<36+len(ops)-36 and r not in users[id],"reuse")
        users[id].add(r)
        op,a,b=ops[id-36]
        sup=visit(r,a,sg,line)|visit(r,b,sg if op=="+" else -sg,line)
        if id in used:ensure(used[id]==sup,"support mismatch")
        used[id]=sup
        return sup
    for r,i in enumerate(index):
        line=[0]*n
        visit(r,*roots[i],line)
        ensure(line==[W[i][j] for j in index],"intermediate")
    shared={j for j,rr in users.items() if len(rr)>=2}
    parts=[{j} for j in shared]
    for j in shared:
        for k in ops[j-36][1:]:
            if k in shared:
                U=[p for p in parts if j in p or k in p]
                parts=[p for p in parts if j not in p and k not in p]+[set.union(*U)]
    covered=0
    total=0
    masks=[]
    for group in parts:
        cells={(a,b) for j in group for a in users[j] for b in used[j]}
        mask=sum(1<<(n*a+b) for a,b in cells)
        gain=sum(len(users[j])-1 for j in group)
        ensure(T.get(mask)==gain and not mask&covered,"component")
        covered|=mask
        total+=gain
        masks.append(mask)
    ensure(len(users)+total==n*8,"savings")
    return sorted(masks),set(users),dict(gates=len(users),saving=total,groups=len(parts),
                                           uses=dict(sorted(Counter(map(len,users.values())).items())),
                                           covered=covered.bit_count(),entries=n*n)

def execute():
    info,nr=regress()
    pairs,W,I,J=geometry()
    data=decode("cover.json")
    p=decode(ROOT/"r07_codex/slp/p36_248_d6.json")
    inventory={}
    gates=set()
    for S in (I,J):
        w=[[W[i][j] for j in S] for i in S]
        T=all_tiles(w)
        masks,U,stats=expand(p,W,pairs,S,T)
        ensure(not gates&U,"mixed wire")
        gates|=U
        stats["candidates"]=len(T)
        inventory[len(S)]=stats
        if S==I:
            rows=validate(data,T,w)
            selected=[sorted(T).index(m) for m in masks]
            mask=sum(1<<i for i in selected)
            selected.extend(len(T)+i for i in range(160) if not rows[i]&mask)
            mask=sum(1<<i for i in selected)
            ensure(all((mask&r).bit_count()==1 for r in rows[:160]),"tokens")
            ensure(all((mask&r).bit_count()<=1 for r in rows[160:176]),"marks")
            loss=sum((mask&r).bit_count() for r in rows[176:])
            ensure(loss==4 and stats["saving"]==52,"attainment")
        else:
            ensure(stats["saving"]==60 and all(T[x]==3 for x in masks),"20 attainment")
    ensure(gates==set(range(72,248)),"middle gates")
    net=Path("lean/Net.lean").read_text()
    tree=Path("lean/Tree.lean").read_text()
    cert=parse_tree(rows,net,tree)
    small=[[W[i][j] for j in I] for i in I]
    catalog=all_tiles(small)
    for i,label in enumerate(["catalog","pricing","incidence","partition","group"]):
        v=deepcopy(data)
        if i==0:v["records"].pop(42)
        if i==1:v["records"][0]["save"]+=1
        if i==2:v["rows"][10]^=1
        if i==3:v["mark"].pop()
        if i==4:v["groups"][0][0]=0
        rejected(lambda:validate(v,catalog,small),label)
    rejected(lambda:parse_tree(rows,net.replace(str(rows[0]),"0",1),tree),"Lean incidence")
    rejected(lambda:parse_tree(rows,net,re.sub(r"\.stop [0-9]+",".stop 160",tree,count=1)),"open leaf")
    rejected(lambda:parse_tree(rows,net,re.sub(r"(\.split [0-9]+ \[)\d+",r"\g<1>177",tree,count=1)),"bad implication")
    match=Path("lean/Match.lean").read_text().split("def witness := ")[1].splitlines()[0]
    ensure(json.loads(match)==selected,"Lean witness")
    return dict(matrices=info,rejections=nr,projection_rejections=8,blocks=inventory,
                proof=cert,ids=selected,loss=loss,intermediate_entries=1296)

if __name__=="__main__":print(json.dumps(execute()))
