import Circuit
set_option autoImplicit false
namespace H20

def val (b : Bool) : Int := if b then -1 else 1
def coeff (c : Wire) (j : I) : Int :=
  (c.map (fun y => (pin j y : Int) * val y.2)).sum

theorem edge (p : Bool) (x : Wire) (j : I) :
    coeff (sign p x) j = val p * coeff x j := by
  cases p with
  | false => simp [sign,val]
  | true =>
    induction x with
    | nil => simp [sign,coeff]
    | cons a x ih =>
      have e : val (!a.2) = -val a.2 := by cases a.2 <;> rfl
      have t : pin j (flipS a) = pin j a := rfl
      simp only [sign,↓reduceIte,List.map_cons,coeff,List.sum_cons,t] at ih ⊢
      change _ * val (!a.2) + _ = _
      rw [e,ih,Int.mul_add,Int.mul_neg]
      simp [val]

theorem gateInteger (p q : Bool) (x y : Wire) (j : I) :
    coeff (sign p x ++ sign q y) j = val p * coeff x j + val q * coeff y j := by
  rw [← edge,← edge]
  simp [coeff]

theorem signCount (h : M) (a : S) (c : Wire) (j : I) :
    val (bit h a j) * coeff c j =
      (hits c j : Int) - 2 * (total c (byCol h j a) : Int) := by
  induction c with
  | nil => simp [coeff,hits]
  | cons x c ih =>
    have localEq : val (bit h a j) * ((pin j x : Int) * val x.2) =
        (pin j x : Int) - 2 * (byCol h j a x : Int) := by
      by_cases e : x.1 = j
      · have e' : ∀ u v : Bool, val u * val v = 1 - 2 * (d u v : Int) := by decide
        simpa [byCol,pin,miss,e] using e' (bit h a j) x.2
      · simp [byCol,pin,e]
    change val (bit h a j) * ((pin j x : Int)*val x.2 + coeff c j) =
      ((pin j x + hits c j : Nat) : Int) - 2 * ((byCol h j a x + total c (byCol h j a) : Nat) : Int)
    rw [Int.mul_add,localEq,ih]
    omega

theorem exactIff (h : M) (a : S) (c : Wire) :
    Exact h a c ↔ ∀ j, coeff c j = val (bit h a j) := by
  constructor
  · intro he j
    have u := signCount h a c j
    specialize he j
    cases e : bit h a j <;> rw [e] at u <;> simp [val] at u ⊢ <;> omega
  · intro he j
    have u := signCount h a c j
    rw [he j] at u
    cases e : bit h a j <;> rw [e] at u <;> simp [val] at u <;> omega

def IntegerTarget (h : M) (s : State) :=
  s.length = 20 ∧
  (∀ t ∈ s, ∃ a, t.r = [a] ∧ ∀ j, coeff t.c j = val (bit h a j)) ∧
  (∀ i, total s (fun t => hits t.r i) = 1)

theorem integer100 {v : List Wire} {g : Nat} {h : M} {s : State}
    (orthogonal : Had h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (errors : Scattered h s) : 100 ≤ g := by
  apply circuit100 orthogonal program outputs _ errors
  refine ⟨matrix.1,?_,matrix.2.2⟩
  intro t ht
  obtain ⟨a,ha,he⟩ := matrix.2.1 t ht
  exact ⟨a,ha,(exactIff h a t.c).mpr he⟩

theorem necessary99 {v : List Wire} {g : Nat} {h : M} {s : State}
    (orthogonal : Had h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (few : g ≤ 99) :
    3 ≤ tally s (miss h) ∨ (∃ i, 2 ≤ tally s (byRow h i)) ∨ (∃ j, 2 ≤ tally s (byCol h j)) := by
  apply Classical.byContradiction
  intro no
  have more := integer100 orthogonal program outputs matrix
  have err : Scattered h s := by
    refine ⟨?_,?_,?_⟩
    · exact Nat.le_of_not_gt (fun a => no (Or.inl a))
    · intro i; exact Nat.le_of_not_gt (fun a => no (Or.inr (Or.inl ⟨i,a⟩)))
    · intro j; exact Nat.le_of_not_gt (fun a => no (Or.inr (Or.inr ⟨j,a⟩)))
  specialize more err
  omega
end H20
#print axioms H20.integer100
#print axioms H20.necessary99
