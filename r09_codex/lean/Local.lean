import Capacity
import Prices
set_option autoImplicit false
namespace H20

def legal (w k b : Nat) : Bool :=
  decide (1 ≤ w ∧ w ≤ 22 ∧ 1 ≤ k ∧ k ≤ 12 ∧ b ≤ 2 ∧ b ≤ k ∧ b ≤ w ∧
    (2 ≤ w → k ≤ cap w + b) ∧ (2 ≤ k → w ≤ cap k + b))

def each (n : Nat) (p : Nat → Bool) := (List.range n).all p

def test (w k b : Nat) : Bool := !legal w k b ||
    (each w fun a => each (b+1) fun e =>
      !(legal a k e && legal (w-a) k (b-e)) ||
        decide (price w k b ≤ 60 + price a k e + price (w-a) k (b-e))) &&
    (each k fun i => each (b+1) fun e =>
      !(legal w i e && legal w (k-i) (b-e)) ||
        decide (price w i e + price w (k-i) (b-e) ≤ price w k b))

def testWidth (w : Nat) := each 13 fun k => each 3 (test w k)
theorem each_get {n : Nat} {p : Nat → Bool} (h : each n p = true) {i : Nat} (hi : i < n) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
theorem tableOK : each 23 testWidth = true := by decide +kernel

theorem stepOK {w k b : Nat} (p : legal w k b = true) : test w k b = true := by
  have := p
  simp only [legal,decide_eq_true_eq] at this
  exact each_get (each_get (each_get tableOK (i:=w) (by omega)) (i:=k) (by omega)) (by omega)

theorem splitOK {a z k e d : Nat} (p : legal (a+z) k (e+d) = true)
    (l : legal a k e = true) (r : legal z k d = true) :
    price (a+z) k (e+d) ≤ 60 + price a k e + price z k d := by
  have h := stepOK p
  simp only [test,p,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have rr := r
  simp only [legal,decide_eq_true_eq] at rr
  have t := each_get (each_get h.1 (i:=a) (by omega)) (i:=e) (by omega)
  simpa [l,r] using t

theorem mergeOK {w i j e d : Nat} (p : legal w (i+j) (e+d) = true)
    (l : legal w i e = true) (r : legal w j d = true) :
    price w i e + price w j d ≤ price w (i+j) (e+d) := by
  have h := stepOK p
  simp only [test,p,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have rr := r
  simp only [legal,decide_eq_true_eq] at rr
  have t := each_get (each_get h.2 (i:=i) (by omega)) (i:=e) (by omega)
  simpa [l,r] using t
end H20
