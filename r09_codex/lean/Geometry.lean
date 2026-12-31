import Init

set_option autoImplicit false
namespace H20
abbrev I := Fin 20
abbrev S := I × Bool
abbrev M := I → I → Bool
def tr (h : M) : M := fun i j => h j i
def U := List.finRange 20

def total {α : Type} (xs : List α) (p : α → Nat) : Nat := (xs.map p).sum
@[simp] theorem nil {α : Type} (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    total (a :: l) f = f a + total l f := by simp [total]
theorem plus {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs <;> simp_all <;> omega
theorem app {α : Type} (l r : List α) (f : α → Nat) :
    total (l ++ r) f = total l f + total r f := by simp [total]
theorem mono {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [cons]; exact Nat.add_le_add (h x) ih
theorem swap {α β : Type} (xs : List α) (ys : List β) (p : α → β → Nat) :
    total xs (fun i => total ys (p i)) = total ys (fun j => total xs (fun i => p i j)) := by
  induction xs with
  | nil => simp only [nil]; induction ys with
    | nil => rfl
    | cons y ys ih => simp only [cons,Nat.zero_add]; exact ih
  | cons x xs ih => simp only [cons, plus, ih]
def hits (xs : List S) (i : I) := total xs (fun x => if x.1 = i then 1 else 0)
def Simple (xs : List S) := ∀ i, hits xs i ≤ 1
theorem oneIndex : ∀ a : I, total U (fun j => if a = j then 1 else 0) = 1 := by
  decide +kernel
theorem mass (xs : List S) : total U (hits xs) = xs.length := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    change total U (fun i => (if x.1 = i then 1 else 0) + hits xs i) = xs.length + 1
    rw [plus, oneIndex, ih, Nat.add_comm]
theorem positive {xs : List S} {x : S} (h : x ∈ xs) : 1 ≤ hits xs x.1 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · simp [hits]
    · have e := ih h
      simp only [hits,cons] at *
      omega
theorem simpleTail {a : S} {xs : List S} (h : Simple (a::xs)) :
    Simple xs ∧ ∀ x ∈ xs, a.1 ≠ x.1 := by
  constructor
  · intro i
    specialize h i
    simp only [hits,cons] at *
    omega
  · intro x hx he
    have e := positive hx
    specialize h x.1
    simp only [hits,cons,he,↓reduceIte] at *
    omega

def bit (h : M) (x : S) (i : I) : Bool := h x.1 i ^^ x.2
def d (a b : Bool) : Nat := if a = b then 0 else 1
def Balanced (h : M) := ∀ a b : S, a.1 ≠ b.1 →
  total U (fun i => d (bit h a i) (bit h b i)) = 10
def Had (h : M) := Balanced h ∧ Balanced (tr h)
def Flat (h : M) (r c : List S) := ∀ a ∈ r, ∀ b ∈ c, bit h a b.1 = b.2

theorem reverseFlat {h : M} {r c : List S} (hf : Flat h r c) : Flat (tr h) c r := by
  intro b hb a ha
  have e := hf a ha b hb
  simp only [bit,tr] at *
  exact (show ∀ x y z : Bool, (x ^^ y) = z → (x ^^ z) = y by decide) _ _ _ e

theorem fifth (a b c d' : I) : ∃ z : I, a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d' ≠ z := by
  apply Classical.byContradiction
  intro hn
  let xs : List S := [(a,false),(b,false),(c,false),(d',false)]
  have bound : total U (fun _ => 1) ≤ total U (hits xs) := by
    apply mono
    intro i
    apply positive (x := (i,false))
    simp [xs]
    by_cases e : a = i
    · exact Or.inl e.symm
    by_cases f : b = i
    · exact Or.inr (Or.inl f.symm)
    by_cases g : c = i
    · exact Or.inr (Or.inr (Or.inl g.symm))
    by_cases m : d' = i
    · exact Or.inr (Or.inr (Or.inr m.symm))
    exact False.elim (hn ⟨i,e,f,g,m⟩)
  rw [mass] at bound
  exact (by decide : ¬20 ≤ 4) bound

def same3 (a b c : Bool) : Nat := if a = b ∧ a = c then 1 else 0
def same4 (a b c e : Bool) : Nat := if a = b ∧ a = c ∧ a = e then 1 else 0
def odd4 (a b c e : Bool) : Nat := if a ^^ b ^^ c ^^ e then 1 else 0
def opp (a b c e t : Bool) : Nat := if a = b ∧ a = c ∧ a = e ∧ a ≠ t then 1 else 0
theorem threeSum (a b c : I → Bool) (l : List I) :
    2 * total l (fun i => same3 (a i) (b i) (c i)) +
      total l (fun i => d (a i) (b i)) + total l (fun i => d (a i) (c i)) +
      total l (fun i => d (b i) (c i)) = 2 * l.length := by
  have eq : ∀ x y z : Bool, 2 * same3 x y z + d x y + d x z + d y z = 2 := by decide
  induction l with
  | nil => simp
  | cons i l ih =>
    have := eq (a i) (b i) (c i)
    simp only [cons,List.length_cons]
    omega
theorem fourSum (a b c e : I → Bool) (l : List I) :
    4 * total l (fun i => same4 (a i) (b i) (c i) (e i)) +
      total l (fun i => d (a i) (b i)) + total l (fun i => d (a i) (c i)) +
      total l (fun i => d (b i) (c i)) + total l (fun i => d (a i) (e i)) +
      total l (fun i => d (b i) (e i)) + total l (fun i => d (c i) (e i)) +
      total l (fun i => odd4 (a i) (b i) (c i) (e i)) = 4 * l.length := by
  have eq : ∀ x y z u : Bool, 4 * same4 x y z u + d x y + d x z + d y z +
    d x u + d y u + d z u + odd4 x y z u = 4 := by decide
  induction l with
  | nil => simp
  | cons i l ih =>
    have := eq (a i) (b i) (c i) (e i)
    simp only [cons,List.length_cons]
    omega
theorem closed (a b c e t : I → Bool) (l : List I)
    (par : total l (fun i => odd4 (a i) (b i) (c i) (e i)) = 0) :
    total l (fun i => d (a i) (t i)) + total l (fun i => d (b i) (t i)) +
    total l (fun i => d (c i) (t i)) + total l (fun i => d (e i) (t i)) +
    2 * total l (fun i => same4 (a i) (b i) (c i) (e i)) =
    2 * l.length + 4 * total l (fun i => opp (a i) (b i) (c i) (e i) (t i)) := by
  have eq : ∀ x y z u v : Bool, odd4 x y z u = 0 → d x v + d y v + d z v + d u v +
    2 * same4 x y z u = 2 + 4 * opp x y z u v := by decide
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [cons,List.length_cons] at par ⊢
    have := eq (a i) (b i) (c i) (e i) (t i) (by omega)
    specialize ih (by omega)
    omega
end H20
