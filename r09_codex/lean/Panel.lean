import Local
set_option autoImplicit false
namespace H20

abbrev Q := S → S → Nat
structure Panel where
  r : List S
  c : List S

def Panel.pay (t : Panel) (q : Q) := total t.r (fun a => total t.c (q a))
def Panel.cost (h : M) (t : Panel) := price t.c.length t.r.length (t.pay (miss h))
def pin (i : I) (x : S) : Nat := if x.1 = i then 1 else 0
def visit (i j : I) : Q := fun x y => pin i x * pin j y
def byRow (h : M) (i : I) : Q := fun x y => pin i x * miss h x y
def byCol (h : M) (j : I) : Q := fun x y => pin j y * miss h x y

theorem scale {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    total l (fun x => k * f x) = k * total l f := by
  induction l <;> simp_all [Nat.mul_add]
theorem visits (t : Panel) (i j : I) :
    t.pay (visit i j) = hits t.r i * hits t.c j := by
  unfold Panel.pay visit
  simp only [scale]
  change total t.r (fun x => pin i x * hits t.c j) = _
  simp only [Nat.mul_comm _ (hits t.c j),scale]
  rfl

def Sparse (m : I → I → Nat) := ∀ i, total U (m i) ≤ 1
def Fits (h : M) (m : I → I → Nat) (p : Q → Nat) :=
  p (miss h) ≤ 2 ∧ (∀ i, p (byRow h i) ≤ 1) ∧ (∀ i, p (byCol h i) ≤ 1) ∧
  (∀ i j, p (visit i j) ≤ 1 + 2*m i j)

theorem term {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ total l f := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [cons]
    rcases List.mem_cons.mp ha with rfl|he
    · omega
    · specialize ih he; omega

theorem budgetRows {h : M} {r c : List S}
    (hb : ∀ i, (Panel.mk r c).pay (byRow h i) ≤ 1) : err h r c ≤ r.length := by
  have bound : ∀ a ∈ r, total c (miss h a) ≤ 1 := by
    intro a ha
    have e := term r (fun x => total c (byRow h a.1 x)) ha
    have := Nat.le_trans e (hb a.1)
    have he : byRow h a.1 a = miss h a := by funext y; simp [byRow,pin]
    rw [he] at this
    exact this
  clear hb
  induction r with
  | nil => simp [err]
  | cons a r ih =>
    specialize ih (fun x hx => bound x (by simp [hx]))
    have := bound a (by simp)
    change total c (miss h a) + err h r c ≤ r.length + 1
    omega

theorem simpleR {m : I → I → Nat} {r c : List S} (hm : Sparse m)
    (hp : ∀ i j, hits r i * hits c j ≤ 1 + 2*m i j) (hw : 2 ≤ c.length) :
    Simple r := by
  intro i
  by_cases hr : 2 ≤ hits r i
  · have small : ∀ j, hits c j ≤ m i j := by
      intro j
      have low := Nat.mul_le_mul_right (hits c j) hr
      have high := Nat.le_trans low (hp i j)
      omega
    have len := Nat.le_trans (mono U small) (hm i)
    rw [mass] at len
    omega
  · omega

theorem limit (w : Nat) : 1 ≤ cap w ∧ cap w ≤ 10 := by
  unfold cap
  repeat' first | split | omega

theorem panelLaw {h : M} {m : I → I → Nat} (hh : Had h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j))
    (t : Panel) (fit : Fits h m t.pay) (pw : 1 ≤ t.c.length) (pk : 1 ≤ t.r.length)
    (width : t.c.length ≤ 22) (tiny : t.c.length = 1 → t.r.length ≤ 12) :
    legal t.c.length t.r.length (t.pay (miss h)) = true := by
  rcases t with ⟨r,c⟩
  obtain ⟨totalB,rows,cols,rect⟩ := fit
  simp only [visits] at rect
  change err h r c ≤ 2 at totalB
  have br := budgetRows rows
  have bc : err h r c ≤ c.length := by
    rw [← err_tr]
    apply budgetRows
    intro j
    specialize cols j
    unfold Panel.pay at cols ⊢
    rw [swap]
    have sym : ∀ a b t : Bool, d (a ^^ b) t = d (a ^^ t) b := by decide
    have eq : (fun x y => byRow (tr h) j y x) = byCol h j := by
      funext x y
      simp only [byRow,byCol,miss,bit,tr]
      rw [sym (h x.1 y.1) y.2 x.2]
    exact (show total r (fun x => total c ((fun a b => byRow (tr h) j b a) x)) ≤ 1 by
      rw [eq]; exact cols)
  have both : 2 ≤ c.length → 2 ≤ r.length →
      r.length ≤ cap c.length + err h r c ∧ c.length ≤ cap r.length + err h r c := by
    intro wc wr
    have sr := simpleR mx rect wc
    have sc := simpleR my (r:=c) (c:=r) (fun i j => by rw [Nat.mul_comm]; exact rect j i) wr
    have t := damagedCap (h:=tr h) ⟨hh.2, hh.1⟩ sc sr wr
    rw [err_tr] at t
    exact ⟨damagedCap hh sr sc wc,t⟩
  change 1 ≤ c.length at pw
  change 1 ≤ r.length at pk
  change c.length ≤ 22 at width
  change c.length = 1 → r.length ≤ 12 at tiny
  change legal c.length r.length (err h r c) = true
  simp only [legal,decide_eq_true_eq]
  have := limit r.length
  have := limit c.length
  omega

end H20
