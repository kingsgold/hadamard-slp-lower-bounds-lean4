import Panel
set_option autoImplicit false
namespace H20

theorem zeroPrice (k b : Nat) : price 1 k b = 0 := by
  change (0 >>> (10*(k-1))) &&& 1023 = 0
  rw [Nat.zero_shiftRight,Nat.zero_and]

abbrev State := List Panel
def tally (s : State) (q : Q) := total s (fun t => t.pay q)
def bill (h : M) (s : State) := total s (Panel.cost h)
def flipS (x : S) : S := (x.1, !x.2)
def Stable (q : Q) := ∀ a b, q (flipS a) (flipS b) = q a b
theorem stableMiss (h : M) : Stable (miss h) := by
  intro a b
  have e : ∀ p x y : Bool, d (p ^^ !x) (!y) = d (p ^^ x) y := by decide
  exact e (h a.1 b.1) a.2 b.2

-- Reverse expansion. Columns are signed leaves, rows are signed paths to outputs.
inductive Run : State → Nat → Prop where
  | done {s : State} (leaf : ∀ t ∈ s, t.c.length = 1) : Run s 0
  | reorder {s z : State} {g : Nat} (same : s.Perm z) (next : Run z g) : Run s g
  | change {x y : Panel} {s : State} {g : Nat}
      (width : x.c.length = y.c.length) (uses : x.r.length = y.r.length)
      (paths : ∀ q, Stable q → x.pay q = y.pay q) (next : Run (y::s) g) : Run (x::s) g
  | share {r t c : List S} {s : State} {g : Nat}
      (a : 0 < r.length) (b : 0 < t.length) (d : 0 < c.length)
      (next : Run (⟨r++t,c⟩::s) g) : Run (⟨r,c⟩::⟨t,c⟩::s) g
  | gate {r x y : List S} {s : State} {g : Nat}
      (a : 0 < r.length) (b : 0 < x.length) (d : 0 < y.length)
      (next : Run (⟨r,x⟩::⟨r,y⟩::s) g) : Run (⟨r,x++y⟩::s) (g+1)
  | extra {s : State} {g : Nat} (next : Run s g) : Run s (g+1)

theorem permTotal {α : Type} {s z : List α} (hz : s.Perm z) (f : α → Nat) :
    total s f = total z f := by
  induction hz with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [cons]; omega
  | trans _ _ h k => exact h.trans k

theorem payR (r t c : List S) (q : Q) :
    (Panel.mk (r++t) c).pay q = (Panel.mk r c).pay q + (Panel.mk t c).pay q := app _ _ _
theorem payC (r x y : List S) (q : Q) :
    (Panel.mk r (x++y)).pay q = (Panel.mk r x).pay q + (Panel.mk r y).pay q := by
  simp only [Panel.pay,app,plus]

theorem transfer {h : M} {m : I → I → Nat} {s z : State} (hf : Fits h m (tally s))
    (he : ∀ q, Stable q → tally s q = tally z q) : Fits h m (tally z) := by
  have sm := stableMiss h
  obtain ⟨u,a,b,c⟩ := hf
  refine ⟨by rw [←he _ sm]; exact u, ?_,?_,?_⟩
  · intro i
    rw [←he _ (show Stable (byRow h i) from fun x y => congrArg (pin i x * ·) (sm x y))]
    exact a i
  · intro i
    rw [←he _ (show Stable (byCol h i) from fun x y => congrArg (pin i y * ·) (sm x y))]
    exact b i
  · intro i j
    rw [←he _ (show Stable (visit i j) from fun _ _ => rfl)]
    exact c i j

theorem part {h : M} {m : I → I → Nat} {s : State} (hf : Fits h m (tally s))
    {x : Panel} (hx : x ∈ s) : Fits h m x.pay := by
  have sub (q : Q) : x.pay q ≤ tally s q := term s (fun t => t.pay q) hx
  obtain ⟨u,a,b,c⟩ := hf
  exact ⟨Nat.le_trans (sub _) u, fun i => Nat.le_trans (sub _) (a i),
    fun i => Nat.le_trans (sub _) (b i),fun i j => Nat.le_trans (sub _) (c i j)⟩

theorem widthBound {h : M} {m : I → I → Nat} {t : Panel} (mx : Sparse m)
    (hf : Fits h m t.pay) (r : 0 < t.r.length) : t.c.length ≤ 22 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos r
  have hp := positive hx
  have e (j : I) : hits t.c j ≤ 1 + 2*m x.1 j := by
    have q := hf.2.2.2 x.1 j
    rw [visits] at q
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) q
  have u := mono U e
  rw [mass,plus,scale] at u
  have a : total U (fun _ => 1) = 20 := by decide +kernel
  have b := mx x.1
  omega

theorem law {h : M} {m : I → I → Nat} (hh : Had h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j)) {r c : List S}
    (hf : Fits h m (Panel.mk r c).pay) (w : 0 < c.length) (k : 0 < r.length)
    (tiny : c.length = 1 → r.length ≤ 12) :
    legal c.length r.length ((Panel.mk r c).pay (miss h)) = true :=
  panelLaw hh mx my _ hf w k (widthBound mx hf k) tiny

theorem shareCost {h : M} {m : I → I → Nat} (hh : Had h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j)) {r t c : List S}
    (a : 0 < r.length) (b : 0 < t.length) (d' : 0 < c.length)
    (f : Fits h m (Panel.mk (r++t) c).pay)
    (l : Fits h m (Panel.mk r c).pay) (u : Fits h m (Panel.mk t c).pay) :
    (Panel.mk r c).cost h + (Panel.mk t c).cost h ≤ (Panel.mk (r++t) c).cost h := by
  by_cases e : c.length = 1
  · simp only [Panel.cost,e,zeroPrice]; omega
  have all := law hh mx my f d' (by simp; omega) (by omega)
  have left := law hh mx my l d' a (by omega)
  have right := law hh mx my u d' b (by omega)
  simp only [Panel.cost,List.length_append,payR] at all ⊢
  exact mergeOK all left right

theorem gateCost {h : M} {m : I → I → Nat} (hh : Had h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j)) {r x y : List S}
    (a : 0 < r.length) (b : 0 < x.length) (d' : 0 < y.length)
    (f : Fits h m (Panel.mk r (x++y)).pay)
    (l : Fits h m (Panel.mk r x).pay) (u : Fits h m (Panel.mk r y).pay) :
    (Panel.mk r (x++y)).cost h ≤ 60 + (Panel.mk r x).cost h + (Panel.mk r y).cost h := by
  have all := law hh mx my f (by simp; omega) a (by simp; omega)
  have small : r.length ≤ 12 := by
    have e := all
    simp only [legal,decide_eq_true_eq] at e
    exact e.2.2.2.1
  have left := law hh mx my l b a (fun _ => small)
  have right := law hh mx my u d' a (fun _ => small)
  simp only [Panel.cost,List.length_append,payC] at all ⊢
  exact splitOK all left right
end H20
