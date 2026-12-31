import Exact
set_option autoImplicit false
namespace H20

abbrev Wire := List S
def sign (b : Bool) (x : Wire) : Wire := if b then x.map flipS else x

-- Store an unfolded signed path list per address, newest first.
-- Both operands can read the same old address. Signs on either edge are free.
inductive Built : List Wire → Nat → Prop where
  | inputs {v : List Wire} (unit : ∀ x ∈ v, x.length = 1) : Built v 0
  | add {v : List Wire} {g : Nat} {x y : Wire}
      (old : Built v g) (left : x ∈ v) (right : y ∈ v) (p q : Bool) :
      Built ((sign p x ++ sign q y)::v) (g+1)

def Uses (s : State) (v : List Wire) :=
  ∀ t ∈ s, t.c ∈ v ∧ 0 < t.r.length

@[simp] theorem signLen (b : Bool) (x : Wire) : (sign b x).length = x.length := by
  cases b <;> simp [sign]

theorem positiveWire {v : List Wire} {g : Nat} (prog : Built v g) :
    ∀ x ∈ v, 0 < x.length := by
  induction prog with
  | inputs unit => intro x hx; rw [unit x hx]; decide
  | @add v g x y old l r p q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have := ih x l
      simp only [List.length_append,signLen]; omega
    · exact ih z hz

theorem moveSign (b : Bool) (r x : Wire) {s : State} {g : Nat}
    (next : Run (⟨sign b r,x⟩::s) g) : Run (⟨r,sign b x⟩::s) g := by
  refine Run.change (signLen b x) (signLen b r).symm ?_ next
  intro q hq
  cases b with
  | false => rfl
  | true =>
    simp only [Panel.pay,sign,↓reduceIte,total,List.map_map]
    have eq : ∀ a, q a ∘ flipS = q (flipS a) := by
      intro a
      funext z
      have e := hq a (flipS z)
      simp [flipS] at e
      exact e.symm
    simp only [eq,Function.comp_def]

-- Gather every demand for the latest address before paying for its two operands.
theorem gather {c : Wire} {v : List Wire} {g : Nat} (hc : 0 < c.length)
    (finish : ∀ r : Wire, 0 < r.length → ∀ s : State, Uses s v → Run (⟨r,c⟩::s) g)
    (s : State) (r : Wire) (hr : 0 < r.length) (use : Uses s (c::v)) :
    Run (⟨r,c⟩::s) g := by
  by_cases all : Uses s v
  · exact finish r hr s all
  have hit : ∃ t ∈ s, t.c = c := by
    apply Classical.byContradiction
    intro e
    apply all
    intro t ht
    have u := use t ht
    exact ⟨(List.mem_cons.mp u.1).resolve_left (fun f => e ⟨t,ht,f⟩),u.2⟩
  obtain ⟨⟨t,x⟩,ht,he⟩ := hit
  change x = c at he
  subst x
  have pt : 0 < t.length := (use _ ht).2
  obtain ⟨a,b,hs⟩ := List.mem_iff_append.mp ht
  rw [hs]
  apply Run.reorder (List.Perm.cons _ List.perm_middle)
  apply Run.share hr pt hc
  refine gather hc finish (a++b) (r++t) (by simp; omega) ?_
  intro y hy
  rw [hs] at use
  exact use y (by simp at hy ⊢; rcases hy with hy|hy <;> simp [hy])
termination_by s.length
decreasing_by simp [hs]

theorem reverseProgram {v : List Wire} {g : Nat} (prog : Built v g)
    {s : State} (out : Uses s v) : Run s g := by
  induction prog generalizing s with
  | inputs unit => exact Run.done (fun t ht => unit _ (out t ht).1)
  | @add v g x y old l r p q ih =>
    let c := sign p x ++ sign q y
    have px : 0 < (sign p x).length := by rw [signLen]; exact positiveWire old x l
    have py : 0 < (sign q y).length := by rw [signLen]; exact positiveWire old y r
    have pc : 0 < c.length := by unfold c; rw [List.length_append]; omega
    by_cases hit : ∃ t ∈ s, t.c = c
    · obtain ⟨⟨t,z⟩,ht,he⟩ := hit
      change z = c at he
      subst z
      have pt : 0 < t.length := (out _ ht).2
      obtain ⟨a,b,hs⟩ := List.mem_iff_append.mp ht
      subst s
      apply Run.reorder List.perm_middle
      refine gather (v:=v) pc ?_ (a++b) t pt ?_
      · intro u hu tail good
        apply Run.gate hu px py
        apply moveSign p
        apply Run.reorder (List.Perm.swap _ _ _)
        apply moveSign q
        apply ih
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl|rfl|hz
        · exact ⟨r,by simp [hu]⟩
        · exact ⟨l,by simp [hu]⟩
        · exact good _ hz
      · intro z hz
        exact out z (by simp at hz ⊢; rcases hz with hz|hz <;> simp [hz])
    · apply Run.extra
      apply ih
      intro t ht
      have u := out t ht
      exact ⟨(List.mem_cons.mp u.1).resolve_left (fun e => hit ⟨t,ht,e⟩),u.2⟩

theorem circuit100 {v : List Wire} {g : Nat} {h : M} {s : State}
    (orthogonal : Had h) (program : Built v g) (outputs : Uses s v)
    (exactMatrix : Target h s) (errors : Scattered h s) : 100 ≤ g :=
  hundred orthogonal exactMatrix errors (reverseProgram program outputs)
end H20
#print axioms H20.circuit100
