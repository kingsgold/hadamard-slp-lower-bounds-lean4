"""Independent checker. No code imports from the construction, search or Lean harness."""
import copy
import json
import re
from itertools import product
from pathlib import Path

def require(p,why):
    if not p: raise ValueError(why)

def admissible(w,k,b):
    if not (1<=w<=22 and 1<=k<=12 and 0<=b<=min(2,k,w)): return False
    # Forbid a clean 2 x 11, 3 x 6, 4 x 5 or transposed rectangle.
    # Erase at most b whole lines on either side.
    for i,j in [(2,11),(3,6),(4,5),(5,4),(6,3),(11,2)]:
        if k>=i and w-b>=j or k-b>=i and w>=j:
            return False
    return True

def check_table(D):
    expected={s for s in product(range(1,23),range(1,13),range(3)) if admissible(*s)}
    require(set(D)==expected,'domain')
    for (w,k,b),v in D.items():
        require(type(v)==int and 0<=v<=1023,'integer')
        if w==1: require(v==0,'leaf')
    require(D[20,1,0]==300 and D[22,1,1]==283,'endpoints')
    splits=merges=eqs=eqm=0
    for (w,k,b),u in D.items():
        for (v,l,d),t in D.items():
            if k==l and (w+v,k,b+d) in D:
                slack=60+u+t-D[w+v,k,b+d]
                require(slack>=0,'gate')
                splits+=1
                eqs+=slack==0
            if w==v and (w,k+l,b+d) in D:
                slack=D[w,k+l,b+d]-u-t
                require(slack>=0,'share')
                merges+=1
                eqm+=slack==0
    require(splits>0 and merges>0,'transitions')
    return dict(states=len(D),ordered_splits=splits,ordered_merges=merges,tight_splits=eqs,tight_merges=eqm,
                minimum_units=18*D[20,1,0]+2*D[22,1,1],capacity_99=60*99)

def prices():
    literal=Path('lean/Prices.lean').read_text()
    chunks=re.findall(r'\| (\d+), (\d+) => (\d+)',literal)
    actual={}
    for x,y,z in chunks:
        w,b,v=map(int,(x,y,z))
        for k in range(1,13):
            v,q=divmod(v,1024)
            if q:
                require((w,k,b) not in actual,'duplicate')
                actual[w,k,b]=q
        require(v==0,'packing')
    reported=json.loads(Path('prices.json').read_text())
    D={(w,k,b):v for w,k,b,v in reported}
    require(len(D)==len(reported) and {s:v for s,v in D.items() if v}==actual,'packing')
    return D

def target(i,j):
    # Four 5x5 quadrants per weighing matrix. Index directions are explicit.
    a,b=i%10,j%10
    k=(j-i)%5 if a<5 else (i-j)%5
    if a<5 and b<5: u,v='++-..','...++'
    elif a<5: u,v='+.+..','.+.-+'
    elif b<5: u,v='+.+..','.+.-+'
    else: u,v='--+..','...--'
    sign={'+':1,'-':-1,'.':0}
    return sign[u[k]]+sign[v[k]]*(1 if i//10==j//10 else -1)

def backward(obj,D,expected):
    h=[[target(i,j) for j in range(20)] for i in range(20)]
    require(obj['matrix']==h,'definition')
    for basis in (h,list(zip(*h))):
        for i,u in enumerate(basis):
            require(all(abs(x)==1 for x in u),'alphabet')
            for j,v in enumerate(basis):
                require(sum(a*b for a,b in zip(u,v))==20*(i==j),'orthogonality')
    gates=obj['gates']
    require(len(gates)==expected and len(obj['outputs'])==20,'cost')
    # Independently expand output addresses towards inputs, without collapsing paths.
    wrong=[]
    for i,line in enumerate(obj['outputs']):
        pending=[(line,1)]
        row=[0]*20
        while pending:
            z,s=pending.pop()
            require(type(z)==int and 0<=z<20+expected,'address')
            if z<20:
                row[z]+=s
                if s!=h[i][z]: wrong.append((i,z))
            else:
                a,op,b=gates[z-20]
                require(op in ('+','-') and type(a)==type(b)==int and 0<=a<z and 0<=b<z,'topology')
                pending.extend([(a,s),(b,s if op=='+' else -s)])
        require(row==h[i],'integer coefficients')
    require(len(wrong)<=2 and all(len(set(side))==len(wrong) for side in zip(*wrong)),'scatter')
    require(len(wrong)*2==expected-100,'error count')
    # Replay sharing as actual panels. Keep signs and repeated inputs for every wire.
    leaves=[[(i,1)] for i in range(20)]
    for z,(a,op,b) in enumerate(gates,20):
        require(0<=a<z and 0<=b<z and op in ('+','-'),'topology')
        leaves.append(leaves[a]+[(j,s if op=='+' else -s) for j,s in leaves[b]])
    def fee(z,rows):
        w,k=len(leaves[z]),len(rows)
        e=sum(s*t!=h[i][j] for i,s in rows for j,t in leaves[z])
        if w==1 and k>12: return 0
        require((w,k,e) in D,'actual panel')
        return D[w,k,e]
    pending=[[] for _ in leaves]
    for i,z in enumerate(obj['outputs']): pending[z].append([(i,1)])
    start=sum(fee(z,rs) for z,uses in enumerate(pending) for rs in uses)
    require(start==6000-17*len(wrong),'start')
    gateLoss=shareLoss=0
    for z in range(19+expected,19,-1):
        require(pending[z],'unused')
        rows=[]
        for incoming in pending[z]:
            before=(fee(z,rows) if rows else 0)+fee(z,incoming)
            rows.extend(incoming)
            diff=fee(z,rows)-before
            require(diff>=0,'share trace')
            shareLoss+=diff
        a,op,b=gates[z-20]
        other=[(i,t if op=='+' else -t) for i,t in rows]
        pending[a].append(rows)
        pending[b].append(other)
        diff=60+fee(a,rows)+fee(b,other)-fee(z,rows)
        require(diff>=0,'split trace')
        gateLoss+=diff
    require(gateLoss+shareLoss==60*expected-start,'conservation')
    return dict(gates=expected,coefficients=400,wrong=wrong,initial=start,
                gate_slack=gateLoss,share_slack=shareLoss)

def paley():
    # Regression from the r07 formula only.
    def cell(i,j):
        a,b=i//2,j//2
        if a==b: return 1 if i%2==j%2==0 else -1
        c=1 if a*b==0 or pow(a-b,8,17)==1 else -1
        return -c if i%2==j%2==1 else c
    pairs=[(0,2),(1,3)]+[(i,38-i+2*(i%2)) for i in range(4,20)]
    mid=[[0]*36 for i in range(36)]
    for i,rs in enumerate(pairs):
        for j,cs in enumerate(pairs):
            a,b,c,d=(cell(r,z) for r in rs for z in cs)
            tile=(a+b+c+d,a-b+c-d,a+b-c-d,a-b-c+d)
            require(sorted(map(abs,tile))==[0,0,0,4],'Paley tiles')
            for t,x in enumerate(tile):mid[2*i+t//2][2*j+t%2]=x//4
    block=set(range(5,36,2))
    for i,u in enumerate(mid):
        require(sum(map(abs,u))==9 and all(not v or (i in block)==(j in block) for j,v in enumerate(u)),'Paley cut')
        for j,v in enumerate(mid):require(sum(a*b for a,b in zip(u,v))==9*(i==j),'Paley gram')
    return {'tiles':324,'coefficients':1296,'block_orders':[16,20],'weight':9}

def audit():
    D=prices()
    table=check_table(D)
    examples=[json.loads(Path(f'h20_{n}.json').read_text()) for n in [100,102,104]]
    runs=[backward(obj,D,n) for obj,n in zip(examples,[100,102,104])]
    neg=[]
    def reject(name,reason,func,*args):
        try: func(*args)
        except ValueError as err:
            require(str(err)==reason,'unexpected reason '+name+' '+str(err))
            neg.append(name)
        else:
            raise ValueError('accepted '+name)
    for key,v,reason in [((2,10,0),61,'gate'),((2,10,0),59,'share'),((1,1,0),1,'leaf'),((20,1,0),301,'endpoints')]:
        test=D.copy()
        test[key]=v
        reject('alter '+str(key)+' to '+str(v),reason,check_table,test)
    reject('remove state','domain',check_table,{s:v for s,v in D.items() if s!=(7,3,2)})
    x=copy.deepcopy(examples[0])
    x['gates'][0][1]='-'
    reject('wrong sign','integer coefficients',backward,x,D,100)
    x=copy.deepcopy(examples[0])
    x['gates'][-1][0]=119
    reject('self reference','topology',backward,x,D,100)
    x=copy.deepcopy(examples[0])
    x['outputs'][1]=x['outputs'][0]
    reject('duplicate output','integer coefficients',backward,x,D,100)
    reject('misbill 99','cost',backward,examples[0],D,99)
    x=copy.deepcopy(examples[-1])
    x['gates'][-1][2]=x['gates'][-2][2]=0
    reject('both errors in column 0','scatter',backward,x,D,104)
    x=copy.deepcopy(examples[-1])
    x['gates'][-2][0]=121
    x['outputs'][0]=123
    x['outputs'][1]=101
    reject('both errors in row 0','scatter',backward,x,D,104)
    return {'table':table,'traces':runs,'negative':neg,'Paley_formula':paley()}

if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
