import Bound
set_option autoImplicit false
namespace H20

-- One path of the prescribed sign plus a matched pair for each wrong sign.
def Exact (h : M) (a : S) (c : List S) : Prop :=
  ∀ j : I, hits c j = 1 + 2 * total c (byCol h j a)
def Target (h : M) (s : State) : Prop :=
  s.length = 20 ∧
  (∀ t ∈ s, ∃ a, t.r = [a] ∧ Exact h a t.c) ∧
  (∀ i, total s (fun t => hits t.r i) = 1)
def Scattered (h : M) (s : State) : Prop :=
  tally s (miss h) ≤ 2 ∧ (∀ i, tally s (byRow h i) ≤ 1) ∧ (∀ j, tally s (byCol h j) ≤ 1)
def atCell (h : M) (i j : I) : Q := fun a b => pin i a * (pin j b * miss h a b)
def mask (h : M) (s : State) : I → I → Nat := fun i j => tally s (atCell h i j)

theorem point {α : Type} (l : List α) {f g : α → Nat} (e : ∀ i ∈ l, f i = g i) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,cons,e _ (by simp),ih (fun j hj => e _ (by simp [hj]))]

theorem pinSum (a : S) (v : Nat) : total U (fun i => pin i a * v) = v := by
  simp only [Nat.mul_comm _ v,scale]
  change v * total U (fun i => if a.1 = i then 1 else 0) = v
  rw [oneIndex,Nat.mul_one]

theorem regroup (s : State) (q : I → Q) :
    total U (fun i => tally s (q i)) =
      tally s (fun a b => total U (fun i => q i a b)) := by
  unfold tally
  rw [swap U s (fun i t => t.pay (q i))]
  apply point
  intro t _
  unfold Panel.pay
  rw [swap U t.r (fun i a => total t.c (q i a))]
  apply point
  intro a _
  exact swap U t.c (fun i => q i a)

theorem sparseMask {h : M} {s : State} (hs : Scattered h s) :
    Sparse (mask h s) ∧ Sparse (fun j i => mask h s i j) := by
  constructor
  · intro i
    unfold mask
    rw [regroup s (atCell h i)]
    have e : (fun a b => total U (fun j => atCell h i j a b)) = byRow h i := by
      funext a b
      simp only [atCell,scale,pinSum]; rfl
    rw [e]
    exact hs.2.1 i
  · intro j
    unfold mask
    rw [regroup s (fun i => atCell h i j)]
    have e : (fun a b => total U (fun i => atCell h i j a b)) = byCol h j := by
      funext a b
      exact pinSum a _
    rw [e]
    exact hs.2.2 j

theorem exactWidth {h : M} {a : S} {c : List S} (hc : Exact h a c) :
    c.length = 20 + 2 * total c (miss h a) := by
  rw [←mass,show hits c = _ from funext hc, plus,scale]
  rw [swap U c (fun i => byCol h i a)]
  have key : (fun b => total U (fun i => byCol h i a b)) = miss h a := by
    funext b; exact pinSum b _
  rw [key]
  rfl

theorem fitsStart {h : M} {s : State} (tgt : Target h s) (hs : Scattered h s) :
    Fits h (mask h s) (tally s) := by
  refine ⟨hs.1,hs.2.1,hs.2.2,?_⟩
  intro i j
  have eq : tally s (visit i j) =
      total s (fun t => hits t.r i + 2 * t.pay (atCell h i j)) := by
    apply point
    intro t ht
    obtain ⟨a,ha,hc⟩ := tgt.2.1 _ ht
    rw [visits,hc j]
    have e : t.pay (atCell h i j) = pin i a * total t.c (byCol h j a) := by
      simp only [Panel.pay,ha,cons,nil,Nat.add_zero]
      exact scale t.c (byCol h j a) (pin i a)
    rw [e,ha,show hits [a] i = pin i a from Nat.add_zero _,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm (pin i a) 2]
  rw [eq,plus,scale,tgt.2.2 i]
  exact Nat.le_refl _

theorem startPrice {h : M} {s : State} (tgt : Target h s) (hs : Scattered h s) :
    bill h s + 17 * tally s (miss h) = 6000 := by
  have eq : ∀ t ∈ s, t.cost h + 17 * t.pay (miss h) = 300 := by
    intro t ht
    obtain ⟨a,ha,hc⟩ := tgt.2.1 _ ht
    have high := Nat.le_trans (term s (fun x => x.pay (byRow h a.1)) ht) (hs.2.1 a.1)
    have same : byRow h a.1 a = miss h a := by funext b; simp [byRow,pin]
    simp only [Panel.cost,Panel.pay,ha,cons,nil,Nat.add_zero,same,List.length_singleton,
      exactWidth hc] at high ⊢
    have e : total t.c (miss h a) = 0 ∨ total t.c (miss h a) = 1 := by omega
    rcases e with e|e <;> rw [e] <;> decide +kernel
  unfold bill tally
  rw [←scale,←plus,point s (g:=fun _ => 300) eq]
  have sum (l : State) : total l (fun _ => 300) = 300*l.length := by
    induction l <;> simp_all only [nil,cons,List.length_nil,List.length_cons] <;> omega
  rw [sum,tgt.1]

theorem hundred {h : M} {s : State} {g : Nat}
    (hh : Had h) (target : Target h s) (noise : Scattered h s) (run : Run s g) :
    100 ≤ g := by
  obtain ⟨mx,my⟩ := sparseMask noise
  have pay := account hh mx my run (fitsStart target noise)
  have need := startPrice target noise
  have b := noise.1
  omega
end H20
#print axioms H20.hundred
