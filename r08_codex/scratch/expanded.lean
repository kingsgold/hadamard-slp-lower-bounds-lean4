import Init
namespace Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Point 0 is infinity. Consecutive pairs of coordinates at each point.
def sq (x : Nat) : Bool := (List.range 17).any fun u => u*u%17 == x
def h (i j : Nat) : Int :=
  let p := i/2
  let q := j/2
  if p == q then (if i%2 + j%2 == 0 then 1 else -1)
  else
    let c : Int := if p == 0 || q == 0 || sq ((p+17-q)%17) then 1 else -1
    if i%2*j%2 == 0 then c else -c

def a (i : Nat) := if i < 4 then i/2 else 2+i/2
def b (i : Nat) := if i < 4 then 2+i/2 else 38-a i+2*(a i%2)
def sign (i : Nat) : Int := if i%2 == 0 then 1 else -1
def scaled (i j : Nat) : Int :=
  h (a i) (a j) + sign i * h (b i) (a j) +
  sign j * (h (a i) (b j) + sign i * h (b i) (b j))
def small (i : Nat) := i ≥ 5 && i%2 == 1
def coord (m i : Nat) := if m == 16 then 5+2*i else if i<4 then i else 2*i-4
def packed (m i : Nat) :=
  let rows := if m == 16 then
    [2852454488,1711866002,167794053,100702505,94392656,157325456,1347454288,
     2425366928,2773549061,1771569161,1343576576,2424935936,17106346,
     134809958,2153402378,546738182]
    else
    [343602648321,22901227648,618484767008,41222209544,2695168273,1617496097,
     688704720913,414833475617,687279179076,412467988868,43034610193,25929188897,
     139829316,43606148,23622343236,39191615108,379309785156,629487435908,
     90195009553,588410937377]
  rows[i]?.getD 0
def w (m i j : Nat) : Int :=
  let v := (packed m i >>> (2*j)) % 4
  if v == 2 then -1 else Int.ofNat v

def separated : Bool :=
  (List.range 36).all fun i => (List.range 36).all fun j =>
    let x := scaled i j
    if small i != small j then x == 0 else x == 0 || x == 4 || x == -4
theorem splitBlocks : separated = true := by decide +kernel
def faithful (m : Nat) := (List.range m).all fun i => (List.range m).all fun j =>
  4 * w m i j == scaled (coord m i) (coord m j)
theorem matrices : faithful 16 && faithful 20 = true := by decide +kernel

-- All ordered component pairs. A class contains columns with a common sign ratio.
def agree (m i k : Nat) (s : Int) (js : List Nat) :=
  js.filter fun j => w m i j * w m k j == s
def mark (i : Nat) : Nat :=
  [0,3,2,1,4,5,6,7,9,8,10,11,13,12,15,14,17,16,18,19][i]?.getD 20

def compatible (m i k : Nat) (g : List Nat) : Bool :=
  decide (g.length ≤ 4) &&
  (if g.length < 3 then true else
    (m != 20 || (!g.contains (mark i) && !g.contains (mark k))) &&
    -- A third row cannot agree on a triple from g.
    ((List.range m).all fun r => r == i || r == k ||
       [1,-1].all fun s => decide ((agree m i r s g).length ≤ 2)) &&
    -- Count users of every internal pair, with its actual relative sign.
    (g.all fun x => g.all fun y => x == y ||
       let bound := if m == 20 then 2 else if g.length == 4 then 3 else 4
       let u := (List.range m).filter fun r => w m r x * w m r y == w m i x * w m i y
       decide (u.length ≤ bound)))

def shape (m : Nat) : Bool :=
  let ids := List.range m
  ids.all fun i =>
    ((ids.filter fun j => w m i j != 0).length == 9) &&
    (m != 20 || (mark i < 20 && mark (mark i) == i && w m i (mark i) != 0)) &&
    (ids.all fun k => w m i k == w m k i &&
      (decide (k ≤ i) || [1,-1].all fun s => compatible m i k (agree m i k s ids)))

theorem geometry16 : shape 16 = true := by decide +kernel
theorem geometry20 : shape 20 = true := by decide +kernel
#print axioms splitBlocks
#print axioms matrices
#print axioms geometry16
#print axioms geometry20
end Cut
