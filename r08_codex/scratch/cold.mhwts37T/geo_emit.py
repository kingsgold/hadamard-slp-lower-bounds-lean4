from geometry import blocks
from pathlib import Path
def to_fun(xs):
    def branch(a,b):
        if a+1==b:return str(xs[a])
        k=(a+b)//2
        return f"(if i < {k} then {branch(a,k)} else {branch(k,b)})"
    return branch(0,len(xs))
def code():
    txt="""import Init
namespace Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def sq (x : Nat) := (107287 : Nat).testBit x
theorem residues : ((List.range 17).all fun x =>
    sq x == ((List.range 17).any fun u => u*u%17 == x)) = true := by decide +kernel

-- Negative sign in the target. Coordinate pairs are consecutive within a point.
def neg (i j : Nat) : Bool :=
  let p := i/2
  let q := j/2
  if p == q then i%2 == 1 || j%2 == 1
  else (!(p == 0 || q == 0 || sq ((p+17-q)%17))) ^^ (i%2 == 1 && j%2 == 1)

def a (p : Nat) := if p < 2 then p else p+2
def b (p : Nat) := if p < 2 then p+2 else 38-a p+2*(p%2)
def small (i : Nat) := i ≥ 5 && i%2 == 1
def index (i : Nat) := if i < 4 then i else if small i then (i-5)/2 else 2+i/2

"""
    for sg,name in ((1,"pos"),(-1,"minus")):
        vals=[to_fun([sum(1<<j for j,x in enumerate(r) if x==sg) for r in w]) for w in blocks()]
        txt+=f"def {name} (m i : Nat) : Nat :=\n  if m == 16 then {vals[0]}\n  else {vals[1]}\n"
    txt+="""
def signAt (i j : Nat) (s : Bool) : Bool :=
  let m := if small i then 16 else 20
  small i == small j &&
    (if s then minus m (index i) else pos m (index i)).testBit (index j)

-- A signed unit at (r,c) means F B F/4 has precisely this nonzero.
def cell (p q : Nat) : Bool :=
  let v := neg (a p) (a q)
  let t := neg (a p) (b q)
  let u := neg (b p) (a q)
  let r := (v ^^ u).toNat
  let c := (v ^^ t).toNat
  ((v ^^ t ^^ u) == neg (b p) (b q)) &&
  ([0,1].all fun x => [0,1].all fun y =>
    [false,true].all fun s =>
      signAt (2*p+x) (2*q+y) s == (x == r && y == c && s == v))
def exactCut := (List.range 18).all fun p => (List.range 18).all (cell p)
theorem matrices : exactCut = true := by decide +kernel

def mark (i : Nat) : Nat :=
  [0,3,2,1,4,5,6,7,9,8,10,11,13,12,15,14,17,16,18,19][i]?.getD 20
def pop (x : Nat) := x &&& (x-1)
def atMost (n x : Nat) : Bool :=
  match n with
  | 0 => x == 0
  | k+1 => atMost k (pop x)
def meets (m i k : Nat) (diff : Bool) : Nat :=
  let x := if diff then minus m k else pos m k
  let y := if diff then pos m k else minus m k
  (pos m i &&& x) ||| (minus m i &&& y)

def compatible (m i k g : Nat) : Bool :=
  atMost 4 g && (atMost 2 g ||
    ((m != 20 || (!g.testBit (mark i) && !g.testBit (mark k))) &&
    -- For the 20-block no third row can even agree on a pair inside g.
    ((List.range m).all fun r => r == i || r == k ||
       [false,true].all fun s => atMost (if m == 20 then 1 else 2) (g &&& meets m i r s)) &&
    -- For a four-column class no constituent pair has four users.
    (atMost 3 g ||
       let cols := (List.range m).filter g.testBit
       cols.all fun x => cols.all fun y => x == y ||
         atMost 3 (meets m x y ((pos m i).testBit x ^^ (pos m i).testBit y)))))

def shape (m : Nat) : Bool :=
  let ids := List.range m
  ids.all fun i =>
    let u := pos m i ||| minus m i
    (pos m i &&& minus m i == 0) && (u >>> m == 0) && atMost 9 u && !atMost 8 u &&
    (m != 20 || (mark i < 20 && mark (mark i) == i && u.testBit (mark i))) &&
    (ids.all fun k => (pos m i).testBit k == (pos m k).testBit i &&
      (minus m i).testBit k == (minus m k).testBit i &&
      (decide (k ≤ i) || [false,true].all fun s => compatible m i k (meets m i k s)))

theorem geometry16 : shape 16 = true := by decide +kernel
theorem geometry20 : shape 20 = true := by decide +kernel
#print axioms residues
#print axioms matrices
#print axioms geometry16
#print axioms geometry20
end Cut
"""
    return txt
if __name__=="__main__":Path("lean/Geometry.lean").write_text(code())
