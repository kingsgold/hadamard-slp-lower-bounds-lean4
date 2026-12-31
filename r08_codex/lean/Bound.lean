import Tree
import Geometry
namespace Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- The credit of a tile is computed from the incidence columns, including fillers.
def weight (f : System) (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => weight f j i + ((f i).testBit j).toNat
def rebate (j : Nat) := (weight net j 160 - loss net [j])/3

def tokens (xs : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tokens xs i + hits (net i) xs

theorem tokens_cons (j : Nat) (xs : List Nat) (n : Nat) :
    tokens (j::xs) n = weight net j n + tokens xs n := by
  induction n with
  | zero => rfl
  | succ i ih => simp only [tokens,weight,hits,ih]; omega

theorem allPaid {xs : List Nat} (p : Packing net xs) (n : Nat) (h : n ≤ 160) :
    tokens xs n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tokens,p.full n (by omega),ih (by omega)]

-- Entries with no penalty cannot dip below zero. To avoid a side assumption
-- on penalties of arbitrary high IDs, count only fully funded credits.
def funded (xs : List Nat) := ∀ j ∈ xs, loss net [j] ≤ weight net j 160
def savings (xs : List Nat) := (xs.map rebate).sum
theorem bill (xs : List Nat) (h : funded xs) :
    3 * savings xs + loss net xs ≤ tokens xs 160 := by
  induction xs with
  | nil => simp [savings,loss,hits]
  | cons j js ih =>
    specialize ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have b := h j (by simp)
    have e : loss net (j::js) = loss net [j] + loss net js := by
      simp only [loss,hits]; omega
    rw [tokens_cons,e]
    change 3 * (rebate j + savings js) + _ ≤ _
    unfold rebate
    omega

theorem lower16 {xs : List Nat} (p : Packing net xs) (h : funded xs) :
    76 ≤ 128 - savings xs := by
  have u := lossBound p nested cert refute
  have v := bill xs h
  rw [allPaid p 160 (by decide)] at v
  omega

-- Width, number of marked cells and quarter-gate credit in a single row.
-- A vertical triple is rounded UP to 3 units per row.
inductive Slice where
  | unused (ink : Bool)
  | pair (ink : Bool)
  | triple
  | quad
  | vertical

def width : Slice → Nat
  | .unused _ => 1
  | .pair _ | .vertical => 2
  | .triple => 3
  | .quad => 4

def marks : Slice → Nat
  | .unused b | .pair b => b.toNat
  | _ => 0

def ticks : Slice → Nat
  | .unused _ => 0
  | .pair _ => 2
  | .triple => 4
  | .quad => 6
  | .vertical => 3

def total {α : Type} (fn : α → Nat) (xs : List α) := (xs.map fn).sum
def rowOK (xs : List Slice) := total width xs = 9 ∧ total marks xs = 1

theorem unitBound (x : Slice) : 2*ticks x + 2*marks x ≤ 3*width x := by
  cases x with
  | unused b | pair b => cases b <;> decide
  | _ => decide

theorem parts (xs : List Slice) :
    2*total ticks xs + 2*total marks xs ≤ 3*total width xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := unitBound x
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem rowBound (xs : List Slice) (v : rowOK xs) : total ticks xs ≤ 12 := by
  have p := parts xs
  rw [v.1,v.2] at p
  omega

theorem sumBound (rs : List (List Slice)) (v : ∀ r ∈ rs, rowOK r) :
    total (total ticks) rs ≤ 12 * rs.length := by
  induction rs with
  | nil => decide
  | cons x xs ih =>
    specialize ih (fun r hr => v r (List.mem_cons_of_mem _ hr))
    have h := rowBound x (v x (by simp))
    rw [total,List.map_cons,List.sum_cons,List.length_cons]
    unfold total at *
    omega

theorem lower20 (rs : List (List Slice)) (n : rs.length = 20) (v : ∀ r ∈ rs, rowOK r) :
    100 ≤ 160 - total (total ticks) rs / 4 := by
  have h := sumBound rs v
  rw [n] at h
  omega

-- Projected cost. Extra gates and rounding of vertical triples can only
-- increase the physical gate count above this expression.
structure Plan where
  ids : List Nat
  smallOK : Packing net ids
  budget : funded ids
  rows : List (List Slice)
  size : rows.length = 20
  largeOK : ∀ r ∈ rows, rowOK r

def count (p : Plan) := 36 + (128 - savings p.ids) +
    (160 - total (total ticks) p.rows / 4) + 36
theorem lower248 (p : Plan) : 248 ≤ count p := by
  have u := lower16 p.smallOK p.budget
  have v := lower20 p.rows p.size p.largeOK
  unfold count
  omega

#print axioms lower16
#print axioms lower20
#print axioms lower248
end Cut
