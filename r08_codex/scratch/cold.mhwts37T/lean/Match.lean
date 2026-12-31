import Bound
namespace Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- The final four columns are unused token fillers.
def witness := [267,331,415,517,566,611,675,756,778,790,814,884,896,910,947,1050,1143,1150,1155,1162]

def checkIDs (xs : List Nat) :=
  ((List.range 160).all fun i => hits (net i) xs == 1) &&
  ((List.range 16).all fun i => decide (hits (net (160+i)) xs ≤ 1)) &&
  (xs.all fun j => decide (loss net [j] ≤ weight net j 160))

theorem accepted : checkIDs witness = true := by decide +kernel
theorem validSmall : Packing net witness ∧ funded witness := by
  have a := accepted
  simp only [checkIDs,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    decide_eq_true_eq] at a
  refine ⟨⟨a.1.1,?_⟩,a.2⟩
  intro i hi h
  have b := a.1.2 (i-160) (by omega)
  rw [show 160 + (i-160) = i by omega] at b
  exact b

def line : List Slice := [.vertical,.vertical,.vertical,.vertical,.unused true]
def model : Plan where
  ids := witness
  smallOK := validSmall.1
  budget := validSmall.2
  rows := List.replicate 20 line
  size := by simp
  largeOK := by
    intro r hr
    have e := (List.mem_replicate.mp hr).2
    subst r
    exact ⟨by decide,by decide⟩

theorem attained : count model = 248 := by decide +kernel

theorem optimal : (∀ p : Plan, 248 ≤ count p) ∧ (∃ p : Plan, count p = 248) :=
  ⟨lower248,model,attained⟩
#print axioms optimal
end Cut
