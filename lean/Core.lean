import Init

set_option autoImplicit false
namespace S07

abbrev I (n : Nat) := Fin n
abbrev S (n : Nat) := I n × Bool
abbrev M (n : Nat) := I n → I n → Bool
abbrev Wire (n : Nat) := List (S n)
abbrev Q (n : Nat) := S n → S n → Nat

def tr {n : Nat} (h : M n) : M n := fun i j => h j i
def U (n : Nat) : List (I n) := List.finRange n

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
  | nil =>
    simp only [nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [cons, Nat.zero_add]; exact ih
  | cons x xs ih => simp only [cons, plus, ih]
theorem scale {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    total l (fun x => k * f x) = k * total l f := by
  induction l <;> simp_all [Nat.mul_add]
theorem term {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ total l f := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [cons]
    rcases List.mem_cons.mp ha with rfl | he
    · omega
    · specialize ih he; omega
theorem zeros {α : Type} {l : List α} {f : α → Nat} (he : ∀ a ∈ l, f a = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons, he _ (by simp), ih (fun a ha => he _ (by simp [ha])), Nat.zero_add]
theorem permTotal {α : Type} {s z : List α} (hz : s.Perm z) (f : α → Nat) :
    total s f = total z f := by
  induction hz with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [cons]; omega
  | trans _ _ h k => exact h.trans k
theorem totalConst {α : Type} (xs : List α) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [cons, ih, List.length_cons, Nat.succ_mul]
    omega
theorem totalNotMem {n : Nat} {xs : List (I n)} {a : I n} (h : a ∉ xs) :
    total xs (fun j => if a = j then 1 else 0) = 0 :=
  zeros (fun j hj => by
    have : a ≠ j := fun e => h (e ▸ hj)
    simp [this])
theorem totalNodupMem {n : Nat} {xs : List (I n)} {a : I n}
    (nd : xs.Nodup) (hm : a ∈ xs) :
    total xs (fun j => if a = j then 1 else 0) = 1 := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp [totalNotMem nd.1]
    · have ne : a ≠ x := fun e => nd.1 (e ▸ hm')
      simp [ne, ih nd.2 hm']
theorem oneIndex {n : Nat} (a : I n) :
    total (U n) (fun j => if a = j then 1 else 0) = 1 :=
  totalNodupMem (List.nodup_finRange n) (List.mem_finRange a)
theorem lengthU (n : Nat) : (U n).length = n := List.length_finRange

def hits {n : Nat} (xs : List (S n)) (i : I n) : Nat :=
  total xs (fun x => if x.1 = i then 1 else 0)
def Simple {n : Nat} (xs : List (S n)) : Prop := ∀ i, hits xs i ≤ 1

theorem mass {n : Nat} (xs : List (S n)) : total (U n) (hits xs) = xs.length := by
  induction xs with
  | nil =>
    change total (U n) (fun _ => 0) = 0
    exact zeros (fun _ _ => rfl)
  | cons x xs ih =>
    change total (U n) (fun i => (if x.1 = i then 1 else 0) + hits xs i) = xs.length + 1
    rw [plus, oneIndex, ih, Nat.add_comm]

theorem positive {n : Nat} {xs : List (S n)} {x : S n} (h : x ∈ xs) :
    1 ≤ hits xs x.1 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [hits]
    · have e := ih h
      simp only [hits, cons] at *
      omega

theorem simpleTail {n : Nat} {a : S n} {xs : List (S n)} (h : Simple (a :: xs)) :
    Simple xs ∧ ∀ x ∈ xs, a.1 ≠ x.1 := by
  constructor
  · intro i
    specialize h i
    simp only [hits, cons] at *
    omega
  · intro x hx he
    have e := positive hx
    specialize h x.1
    simp only [hits, cons, he, ↓reduceIte] at *
    omega

theorem hitsFilter {n : Nat} (xs : List (S n)) (p : S n → Bool) (i : I n) :
    hits (xs.filter p) i ≤ hits xs i := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    unfold hits at ih ⊢
    by_cases hp : p x = true
    · simp [hp, cons]; omega
    · simp [hp, cons]; omega

theorem hitsFilterEq {n : Nat} (xs : List (S n)) (j0 i : I n) (ne : i ≠ j0) :
    hits (xs.filter (fun y => y.1 != j0)) i = hits xs i := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    unfold hits at ih ⊢
    by_cases hx : x.1 = j0
    · simp [hx, ne.symm, cons, ih]
    · have hb : (x.1 != j0) = true := by simp [hx]
      simp [hb, cons, ih]

theorem hitsFilterSelf {n : Nat} (xs : List (S n)) (j0 : I n) :
    hits (xs.filter (fun y => y.1 != j0)) j0 = 0 := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    unfold hits at ih ⊢
    by_cases hx : x.1 = j0
    · simp [hx, ih]
    · have hb : (x.1 != j0) = true := by simp [hx]
      simp [hb, hx, cons, ih]

theorem filterLenAdd {n : Nat} (xs : List (S n)) (j0 : I n) :
    (xs.filter (fun y => y.1 != j0)).length + hits xs j0 = xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    by_cases hx : x.1 = j0
    · simp [hx, hits, cons] at ih ⊢; omega
    · have hb : (x.1 != j0) = true := by simp [hx]
      simp [hb, hx, hits, cons] at ih ⊢; omega

theorem support {n : Nat} {xs : List (S n)} (hs : Simple xs) (f : I n → Nat)
    (h : ∀ y ∈ xs, f y.1 ≥ 1) : xs.length ≤ total (U n) f := by
  rw [← mass]
  apply mono
  intro i
  have he : hits xs i = 0 ∨ ∃ a ∈ xs, a.1 = i := by
    induction xs with
    | nil => exact Or.inl rfl
    | cons x xs ih =>
      by_cases e : x.1 = i
      · exact Or.inr ⟨x, by simp, e⟩
      rcases ih (simpleTail hs).1 (fun z hz => h z (by simp [hz])) with t | ⟨y, hy, he⟩
      · left; simp [hits, e] at t ⊢; exact t
      · exact Or.inr ⟨y, by simp [hy], he⟩
  rcases he with t | ⟨a, ha, rfl⟩
  · omega
  · exact Nat.le_trans (hs _) (h a ha)

def bit {n : Nat} (h : M n) (x : S n) (i : I n) : Bool := h x.1 i ^^ x.2
def d (a b : Bool) : Nat := if a = b then 0 else 1
def Balanced (n half : Nat) (h : M n) : Prop :=
  ∀ a b : S n, a.1 ≠ b.1 → total (U n) (fun i => d (bit h a i) (bit h b i)) = half
def Had (n half : Nat) (h : M n) : Prop := Balanced n half h ∧ Balanced n half (tr h)
def Flat {n : Nat} (h : M n) (r c : List (S n)) : Prop :=
  ∀ a ∈ r, ∀ b ∈ c, bit h a b.1 = b.2

theorem reverseFlat {n : Nat} {h : M n} {r c : List (S n)} (hf : Flat h r c) :
    Flat (tr h) c r := by
  intro b hb a ha
  have e := hf a ha b hb
  simp only [bit, tr] at *
  exact (show ∀ x y z : Bool, (x ^^ y) = z → (x ^^ z) = y by decide) _ _ _ e

theorem fifth {n : Nat} (hn : 5 ≤ n) (a b c d' : I n) :
    ∃ z : I n, a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d' ≠ z := by
  apply Classical.byContradiction
  intro hno
  let xs : List (S n) := [(a, false), (b, false), (c, false), (d', false)]
  have bound : total (U n) (fun _ => 1) ≤ total (U n) (hits xs) := by
    apply mono
    intro i
    apply positive (x := (i, false))
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true]
    by_cases e : a = i
    · exact Or.inl e.symm
    by_cases f : b = i
    · exact Or.inr (Or.inl f.symm)
    by_cases g : c = i
    · exact Or.inr (Or.inr (Or.inl g.symm))
    by_cases m : d' = i
    · exact Or.inr (Or.inr (Or.inr m.symm))
    exact False.elim (hno ⟨i, e, f, g, m⟩)
  rw [mass, totalConst, lengthU] at bound
  change n * 1 ≤ 4 at bound
  omega

def same3 (a b c : Bool) : Nat := if a = b ∧ a = c then 1 else 0
def same4 (a b c e : Bool) : Nat := if a = b ∧ a = c ∧ a = e then 1 else 0
def same5 (a b c e f : Bool) : Nat := if a = b ∧ a = c ∧ a = e ∧ a = f then 1 else 0
def odd4 (a b c e : Bool) : Nat := if a ^^ b ^^ c ^^ e then 1 else 0
def opp (a b c e t : Bool) : Nat := if a = b ∧ a = c ∧ a = e ∧ a ≠ t then 1 else 0

theorem threeSum {n : Nat} (a b c : I n → Bool) (l : List (I n)) :
    2 * total l (fun i => same3 (a i) (b i) (c i)) +
      total l (fun i => d (a i) (b i)) + total l (fun i => d (a i) (c i)) +
      total l (fun i => d (b i) (c i)) = 2 * l.length := by
  have eq : ∀ x y z : Bool, 2 * same3 x y z + d x y + d x z + d y z = 2 := by decide
  induction l with
  | nil => simp
  | cons i l ih =>
    have := eq (a i) (b i) (c i)
    simp only [cons, List.length_cons]
    omega

theorem fourSum {n : Nat} (a b c e : I n → Bool) (l : List (I n)) :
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
    simp only [cons, List.length_cons]
    omega

theorem closed {n : Nat} (a b c e t : I n → Bool) (l : List (I n))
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
    simp only [cons, List.length_cons] at par ⊢
    have := eq (a i) (b i) (c i) (e i) (t i) (by omega)
    specialize ih (by omega)
    omega

theorem fiveSum {n : Nat} (a b c e f : I n → Bool) (l : List (I n)) :
    6 * total l (fun i => same5 (a i) (b i) (c i) (e i) (f i)) +
      total l (fun i => d (a i) (b i)) + total l (fun i => d (a i) (c i)) +
      total l (fun i => d (a i) (e i)) + total l (fun i => d (a i) (f i)) +
      total l (fun i => d (b i) (c i)) + total l (fun i => d (b i) (e i)) +
      total l (fun i => d (b i) (f i)) + total l (fun i => d (c i) (e i)) +
      total l (fun i => d (c i) (f i)) + total l (fun i => d (e i) (f i)) ≤
      6 * l.length := by
  have eq : ∀ x1 x2 x3 x4 x5 : Bool,
      6 * same5 x1 x2 x3 x4 x5 +
      d x1 x2 + d x1 x3 + d x1 x4 + d x1 x5 +
      d x2 x3 + d x2 x4 + d x2 x5 +
      d x3 x4 + d x3 x5 + d x4 x5 ≤ 6 := by decide
  induction l with
  | nil => simp
  | cons i l ih =>
    have := eq (a i) (b i) (c i) (e i) (f i)
    simp only [cons, List.length_cons]
    omega

theorem match2Gen {n half : Nat} {h : M n} {r c : List (S n)} (bal : Balanced n half h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 2 ≤ r.length) :
    c.length + half ≤ n := by
  match r with
  | a :: b :: _ =>
    have ab := (simpleTail hs).2 b (by simp)
    have bound := support hc (fun i => if bit h a i = bit h b i then 1 else 0)
      (fun y hy => by simp [hf a (by simp) y hy, hf b (by simp) y hy])
    have eq := plus (U n) (fun i => if bit h a i = bit h b i then 1 else 0)
        (fun i => d (bit h a i) (bit h b i))
    have one : (fun i => (if bit h a i = bit h b i then 1 else 0) +
        d (bit h a i) (bit h b i)) = fun _ => 1 := by
      funext i; unfold d; split <;> rfl
    rw [one, bal a b ab, totalConst, lengthU] at eq
    omega
  | [] | [_] => simp at m

theorem match3Gen {n half : Nat} {h : M n} {r c : List (S n)} (bal : Balanced n half h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 3 ≤ r.length) :
    2 * c.length + 3 * half ≤ 2 * n := by
  match r with
  | a :: b :: z :: _ =>
    obtain ⟨hs', ha⟩ := simpleTail hs
    obtain ⟨_, hb⟩ := simpleTail hs'
    have bound := support hc (fun i => same3 (bit h a i) (bit h b i) (bit h z i))
      (fun y hy => by simp [same3, hf a (by simp) y hy, hf b (by simp) y hy, hf z (by simp) y hy])
    have eq := threeSum (bit h a) (bit h b) (bit h z) (U n)
    rw [bal a b (ha _ (by simp)), bal a z (ha _ (by simp)), bal b z (hb _ (by simp)), lengthU] at eq
    omega
  | [] | [_] | [_, _] => simp at m

theorem match4Gen {n half : Nat} (hn : 5 ≤ n) (hhalf : 2 * half = n)
    {h : M n} {r c : List (S n)} (bal : Balanced n half h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 4 ≤ r.length) :
    4 * c.length + 6 * half ≤ 4 * n ∧
      (4 * c.length + 6 * half = 4 * n → c.length % 2 = 0) := by
  match r with
  | a :: b :: z :: e :: _ =>
    obtain ⟨hs', ha⟩ := simpleTail hs
    obtain ⟨hs'', hb⟩ := simpleTail hs'
    obtain ⟨_, hz⟩ := simpleTail hs''
    have bound := support hc (fun i => same4 (bit h a i) (bit h b i) (bit h z i) (bit h e i))
      (fun y hy => by simp [same4, hf a (by simp) y hy, hf b (by simp) y hy,
        hf z (by simp) y hy, hf e (by simp) y hy])
    have eq := fourSum (bit h a) (bit h b) (bit h z) (bit h e) (U n)
    rw [bal a b (ha _ (by simp)), bal a z (ha _ (by simp)), bal b z (hb _ (by simp)),
        bal a e (ha _ (by simp)), bal b e (hb _ (by simp)), bal z e (hz _ (by simp)),
        lengthU] at eq
    constructor
    · omega
    · intro tight
      obtain ⟨i, ai, bi, zi, ei⟩ := fifth hn a.1 b.1 z.1 e.1
      let t : S n := (i, false)
      have test := closed (bit h a) (bit h b) (bit h z) (bit h e) (bit h t) (U n) (by omega)
      rw [bal a t ai, bal b t bi, bal z t zi, bal e t ei, lengthU] at test
      omega
  | [] | [_] | [_, _] | [_, _, _] => simp at m

theorem match5Gen {n half : Nat} {h : M n} {r c : List (S n)} (bal : Balanced n half h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 5 ≤ r.length) :
    6 * c.length + 10 * half ≤ 6 * n := by
  match r with
  | a :: b :: z :: e :: f :: _ =>
    obtain ⟨hs1, ha⟩ := simpleTail hs
    obtain ⟨hs2, hb⟩ := simpleTail hs1
    obtain ⟨hs3, hz⟩ := simpleTail hs2
    obtain ⟨_, he⟩ := simpleTail hs3
    have bound := support hc (fun i => same5 (bit h a i) (bit h b i) (bit h z i) (bit h e i) (bit h f i))
      (fun y hy => by simp [same5, hf a (by simp) y hy, hf b (by simp) y hy,
        hf z (by simp) y hy, hf e (by simp) y hy, hf f (by simp) y hy])
    have eq := fiveSum (bit h a) (bit h b) (bit h z) (bit h e) (bit h f) (U n)
    rw [bal a b (ha _ (by simp)), bal a z (ha _ (by simp)), bal a e (ha _ (by simp)), bal a f (ha _ (by simp)),
        bal b z (hb _ (by simp)), bal b e (hb _ (by simp)), bal b f (hb _ (by simp)),
        bal z e (hz _ (by simp)), bal z f (hz _ (by simp)), bal e f (he _ (by simp)),
        lengthU] at eq
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at m

def miss {n : Nat} (h : M n) (x y : S n) : Nat := d (bit h x y.1) y.2
def hitS {n : Nat} (h : M n) (x y : S n) : Nat := if bit h x y.1 = y.2 then 1 else 0
def err {n : Nat} (h : M n) (r c : List (S n)) : Nat := total r (fun x => total c (miss h x))

theorem err_tr {n : Nat} (h : M n) (r c : List (S n)) : err (tr h) c r = err h r c := by
  unfold err
  rw [swap]
  have sym : ∀ a b c : Bool, d (a ^^ b) c = d (a ^^ c) b := by decide
  simp only [miss, bit, tr, sym (h _ _) _ _]
  rfl

theorem cleanRow {n : Nat} {h : M n} {x : S n} {c : List (S n)}
    (hz : total c (miss h x) = 0) : ∀ y ∈ c, bit h x y.1 = y.2 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    simp only [cons] at hz
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · by_cases e : bit h x y.1 = y.2
      · exact e
      · simp [miss, d, e] at hz
    · exact ih (by omega) y hy

theorem removeErrors {n : Nat} (h : M n) (c r : List (S n)) :
    ∃ rs, Flat h rs c ∧ (∀ i, hits rs i ≤ hits r i) ∧ r.length ≤ rs.length + err h r c := by
  induction r with
  | nil => exact ⟨[], by simp [Flat], fun i => Nat.le_refl _, by simp⟩
  | cons x r ih =>
    obtain ⟨rs, good, sub, sz⟩ := ih
    have eq : err h (x :: r) c = total c (miss h x) + err h r c := cons _ _ _
    by_cases hz : total c (miss h x) = 0
    · refine ⟨x :: rs, ?_, ?_, by rw [eq]; simp only [List.length_cons]; omega⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact cleanRow hz
        · exact good a ha
      · intro i; simp only [hits, cons]; exact Nat.add_le_add_left (sub i) _
    · refine ⟨rs, good, ?_, by rw [eq]; simp only [List.length_cons]; omega⟩
      intro i
      specialize sub i
      simp only [hits, cons] at *
      omega

structure Panel (n : Nat) where
  r : List (S n)
  c : List (S n)

def Panel.pay {n : Nat} (t : Panel n) (q : Q n) : Nat := total t.r (fun a => total t.c (q a))
def pin {n : Nat} (i : I n) (x : S n) : Nat := if x.1 = i then 1 else 0
def visit {n : Nat} (i j : I n) : Q n := fun x y => pin i x * pin j y
def byRow {n : Nat} (h : M n) (i : I n) : Q n := fun x y => pin i x * miss h x y
def byCol {n : Nat} (h : M n) (j : I n) : Q n := fun x y => pin j y * miss h x y
def cellMiss {n : Nat} (h : M n) (i j : I n) : Q n := fun x y => pin i x * pin j y * miss h x y
def cellHit {n : Nat} (h : M n) (i j : I n) : Q n := fun x y => pin i x * pin j y * hitS h x y
def colHit {n : Nat} (h : M n) (j : I n) : Q n := fun x y => pin j y * hitS h x y

theorem visits {n : Nat} (t : Panel n) (i j : I n) :
    t.pay (visit i j) = hits t.r i * hits t.c j := by
  unfold Panel.pay visit
  simp only [scale]
  change total t.r (fun x => pin i x * hits t.c j) = _
  simp only [Nat.mul_comm _ (hits t.c j), scale]
  rfl

theorem visitSplit {n : Nat} (h : M n) (t : Panel n) (i j : I n) :
    t.pay (cellHit h i j) + t.pay (cellMiss h i j) = t.pay (visit i j) := by
  unfold Panel.pay
  rw [← plus]
  apply congrArg (total t.r)
  funext x
  rw [← plus]
  apply congrArg (total t.c)
  funext y
  unfold cellHit cellMiss visit hitS miss d
  split <;> omega

theorem colSplit {n : Nat} (h : M n) (t : Panel n) (j : I n) :
    t.pay (colHit h j) + t.pay (byCol h j) = t.r.length * hits t.c j := by
  have eq : t.pay (colHit h j) + t.pay (byCol h j) = total t.r (fun _ => hits t.c j) := by
    unfold Panel.pay
    rw [← plus]
    apply congrArg (total t.r)
    funext x
    rw [← plus]
    have e : (fun y => colHit h j x y + byCol h j x y) = fun y => if y.1 = j then 1 else 0 := by
      funext y
      unfold colHit byCol pin hitS miss d
      split <;> split <;> omega
    rw [e]
    rfl
  rw [eq, totalConst]

abbrev State (n : Nat) := List (Panel n)
def tally {n : Nat} (s : State n) (q : Q n) : Nat := total s (fun t => t.pay q)
def flipS {n : Nat} (x : S n) : S n := (x.1, !x.2)
def Stable {n : Nat} (q : Q n) : Prop := ∀ a b, q (flipS a) (flipS b) = q a b

theorem stableMiss {n : Nat} (h : M n) : Stable (miss h) := by
  intro a b
  have e : ∀ p x y : Bool, d (p ^^ !x) (!y) = d (p ^^ x) y := by decide
  exact e (h a.1 b.1) a.2 b.2

theorem stableHit {n : Nat} (h : M n) : Stable (hitS h) := by
  intro a b
  have e : ∀ p x y : Bool, (if (p ^^ !x) = !y then 1 else 0) = (if (p ^^ x) = y then 1 else 0) := by decide
  exact e (h a.1 b.1) a.2 b.2

theorem stableVisit {n : Nat} (i j : I n) : Stable (visit i j) := fun _ _ => rfl
theorem stableByRow {n : Nat} (h : M n) (i : I n) : Stable (byRow h i) :=
  fun x y => congrArg (pin i x * ·) (stableMiss h x y)
theorem stableByCol {n : Nat} (h : M n) (j : I n) : Stable (byCol h j) :=
  fun x y => congrArg (pin j y * ·) (stableMiss h x y)
theorem stableCellMiss {n : Nat} (h : M n) (i j : I n) : Stable (cellMiss h i j) :=
  fun x y => congrArg (pin i x * pin j y * ·) (stableMiss h x y)
theorem stableCellHit {n : Nat} (h : M n) (i j : I n) : Stable (cellHit h i j) :=
  fun x y => congrArg (pin i x * pin j y * ·) (stableHit h x y)
theorem stableColHit {n : Nat} (h : M n) (j : I n) : Stable (colHit h j) :=
  fun x y => congrArg (pin j y * ·) (stableHit h x y)

inductive Run {n : Nat} : State n → Nat → Prop where
  | done {s : State n} (leaf : ∀ t ∈ s, t.c.length = 1) : Run s 0
  | reorder {s z : State n} {g : Nat} (same : s.Perm z) (next : Run z g) : Run s g
  | change {x y : Panel n} {s : State n} {g : Nat}
      (width : x.c.length = y.c.length) (uses : x.r.length = y.r.length)
      (paths : ∀ q, Stable q → x.pay q = y.pay q) (next : Run (y :: s) g) : Run (x :: s) g
  | share {r t c : Wire n} {s : State n} {g : Nat}
      (a : 0 < r.length) (b : 0 < t.length) (d' : 0 < c.length)
      (next : Run (⟨r ++ t, c⟩ :: s) g) : Run (⟨r, c⟩ :: ⟨t, c⟩ :: s) g
  | gate {r x y : Wire n} {s : State n} {g : Nat}
      (a : 0 < r.length) (b : 0 < x.length) (d' : 0 < y.length)
      (next : Run (⟨r, x⟩ :: ⟨r, y⟩ :: s) g) : Run (⟨r, x ++ y⟩ :: s) (g + 1)
  | extra {s : State n} {g : Nat} (next : Run s g) : Run s (g + 1)

theorem payR {n : Nat} (r t c : Wire n) (q : Q n) :
    (Panel.mk (r ++ t) c).pay q = (Panel.mk r c).pay q + (Panel.mk t c).pay q := app _ _ _
theorem payC {n : Nat} (r x y : Wire n) (q : Q n) :
    (Panel.mk r (x ++ y)).pay q = (Panel.mk r x).pay q + (Panel.mk r y).pay q := by
  simp only [Panel.pay, app, plus]

def sign {n : Nat} (b : Bool) (x : Wire n) : Wire n := if b then x.map flipS else x

@[simp] theorem signLen {n : Nat} (b : Bool) (x : Wire n) : (sign b x).length = x.length := by
  cases b <;> simp [sign]

theorem signHits {n : Nat} (b : Bool) (x : Wire n) (i : I n) :
    hits (sign b x) i = hits x i := by
  cases b with
  | false => rfl
  | true =>
    simp only [sign, ↓reduceIte, hits, total, List.map_map]
    rfl

inductive Built {n : Nat} : List (Wire n) → Nat → Prop where
  | inputs {v : List (Wire n)} (unit : ∀ x ∈ v, x.length = 1) : Built v 0
  | add {v : List (Wire n)} {g : Nat} {x y : Wire n}
      (old : Built v g) (left : x ∈ v) (right : y ∈ v) (p q : Bool) :
      Built ((sign p x ++ sign q y) :: v) (g + 1)

def Uses {n : Nat} (s : State n) (v : List (Wire n)) : Prop :=
  ∀ t ∈ s, t.c ∈ v ∧ 0 < t.r.length

theorem positiveWire {n : Nat} {v : List (Wire n)} {g : Nat} (prog : Built v g) :
    ∀ x ∈ v, 0 < x.length := by
  induction prog with
  | inputs unit => intro x hx; rw [unit x hx]; decide
  | @add v g x y old l r p q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have := ih x l
      simp only [List.length_append, signLen]; omega
    · exact ih z hz

theorem moveSign {n : Nat} (b : Bool) (r x : Wire n) {s : State n} {g : Nat}
    (next : Run (⟨sign b r, x⟩ :: s) g) : Run (⟨r, sign b x⟩ :: s) g := by
  refine Run.change (signLen b x) (signLen b r).symm ?_ next
  intro q hq
  cases b with
  | false => rfl
  | true =>
    simp only [Panel.pay, sign, ↓reduceIte, total, List.map_map]
    have eq : ∀ a, q a ∘ flipS = q (flipS a) := by
      intro a
      funext z
      have e := hq a (flipS z)
      simp [flipS] at e
      exact e.symm
    simp only [eq, Function.comp_def]

theorem gather {n : Nat} {c : Wire n} {v : List (Wire n)} {g : Nat} (hc : 0 < c.length)
    (finish : ∀ r : Wire n, 0 < r.length → ∀ s : State n, Uses s v → Run (⟨r, c⟩ :: s) g)
    (s : State n) (r : Wire n) (hr : 0 < r.length) (use : Uses s (c :: v)) :
    Run (⟨r, c⟩ :: s) g := by
  by_cases all : Uses s v
  · exact finish r hr s all
  have hit : ∃ t ∈ s, t.c = c := by
    apply Classical.byContradiction
    intro e
    apply all
    intro t ht
    have u := use t ht
    exact ⟨(List.mem_cons.mp u.1).resolve_left (fun f => e ⟨t, ht, f⟩), u.2⟩
  obtain ⟨⟨t, x⟩, ht, he⟩ := hit
  change x = c at he
  subst x
  have pt : 0 < t.length := (use _ ht).2
  obtain ⟨a, b, hs⟩ := List.mem_iff_append.mp ht
  rw [hs]
  apply Run.reorder (List.Perm.cons _ List.perm_middle)
  apply Run.share hr pt hc
  refine gather hc finish (a ++ b) (r ++ t) (by simp; omega) ?_
  intro y hy
  rw [hs] at use
  exact use y (by simp at hy ⊢; rcases hy with hy | hy <;> simp [hy])
termination_by s.length
decreasing_by simp [hs]

theorem reverseProgram {n : Nat} {v : List (Wire n)} {g : Nat} (prog : Built v g)
    {s : State n} (out : Uses s v) : Run s g := by
  induction prog generalizing s with
  | inputs unit => exact Run.done (fun t ht => unit _ (out t ht).1)
  | @add v g x y old l r p q ih =>
    let c := sign p x ++ sign q y
    have px : 0 < (sign p x).length := by rw [signLen]; exact positiveWire old x l
    have py : 0 < (sign q y).length := by rw [signLen]; exact positiveWire old y r
    have pc : 0 < c.length := by unfold c; rw [List.length_append]; omega
    by_cases hit : ∃ t ∈ s, t.c = c
    · obtain ⟨⟨t, z⟩, ht, he⟩ := hit
      change z = c at he
      subst z
      have pt : 0 < t.length := (out _ ht).2
      obtain ⟨a, b, hs⟩ := List.mem_iff_append.mp ht
      subst s
      apply Run.reorder List.perm_middle
      refine gather (v := v) pc ?_ (a ++ b) t pt ?_
      · intro u hu tail good
        apply Run.gate hu px py
        apply moveSign p
        apply Run.reorder (List.Perm.swap _ _ _)
        apply moveSign q
        apply ih
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact ⟨r, by simp [hu]⟩
        · exact ⟨l, by simp [hu]⟩
        · exact good _ hz
      · intro z hz
        exact out z (by simp at hz ⊢; rcases hz with hz | hz <;> simp [hz])
    · apply Run.extra
      apply ih
      intro t ht
      have u := out t ht
      exact ⟨(List.mem_cons.mp u.1).resolve_left (fun e => hit ⟨t, ht, e⟩), u.2⟩

def Exact {n : Nat} (h : M n) (a : S n) (c : Wire n) : Prop :=
  ∀ j, hits c j = 1 + 2 * total c (byCol h j a)

def Target {n : Nat} (h : M n) (s : State n) : Prop :=
  s.length = n ∧ (∀ t ∈ s, ∃ a, t.r = [a] ∧ Exact h a t.c) ∧
  (∀ i, total s (fun t => hits t.r i) = 1)

def val (b : Bool) : Int := if b then -1 else 1
def coeff {n : Nat} (c : Wire n) (j : I n) : Int :=
  (c.map (fun y => (pin j y : Int) * val y.2)).sum

theorem edge {n : Nat} (p : Bool) (x : Wire n) (j : I n) :
    coeff (sign p x) j = val p * coeff x j := by
  cases p with
  | false => simp [sign, val]
  | true =>
    induction x with
    | nil => simp [sign, coeff]
    | cons a x ih =>
      have e : val (!a.2) = -val a.2 := by cases a.2 <;> rfl
      have t : pin j (flipS a) = pin j a := rfl
      simp only [sign, ↓reduceIte, List.map_cons, coeff, List.sum_cons, t] at ih ⊢
      change _ * val (!a.2) + _ = _
      rw [e, ih, Int.mul_add, Int.mul_neg]
      simp [val]

theorem gateInteger {n : Nat} (p q : Bool) (x y : Wire n) (j : I n) :
    coeff (sign p x ++ sign q y) j = val p * coeff x j + val q * coeff y j := by
  rw [← edge, ← edge]
  simp [coeff]

theorem signCount {n : Nat} (h : M n) (a : S n) (c : Wire n) (j : I n) :
    val (bit h a j) * coeff c j =
      (hits c j : Int) - 2 * (total c (byCol h j a) : Int) := by
  induction c with
  | nil => simp [coeff, hits]
  | cons x c ih =>
    have localEq : val (bit h a j) * ((pin j x : Int) * val x.2) =
        (pin j x : Int) - 2 * (byCol h j a x : Int) := by
      by_cases e : x.1 = j
      · have e' : ∀ u v : Bool, val u * val v = 1 - 2 * (d u v : Int) := by decide
        simpa [byCol, pin, miss, e] using e' (bit h a j) x.2
      · simp [byCol, pin, e]
    change val (bit h a j) * ((pin j x : Int) * val x.2 + coeff c j) =
      ((pin j x + hits c j : Nat) : Int) - 2 * ((byCol h j a x + total c (byCol h j a) : Nat) : Int)
    rw [Int.mul_add, localEq, ih]
    omega

theorem exactIff {n : Nat} (h : M n) (a : S n) (c : Wire n) :
    Exact h a c ↔ ∀ j, coeff c j = val (bit h a j) := by
  constructor
  · intro he j
    have u := signCount h a c j
    specialize he j
    cases e : bit h a j <;> rw [e] at u <;> simp [val] at u ⊢ <;> omega
  · intro he j
    have u := signCount h a c j
    rw [he j] at u
    cases e : bit h a j <;> rw [e] at u <;> simp [val] at u ⊢ <;> omega

def IntegerTarget {n : Nat} (h : M n) (s : State n) : Prop :=
  s.length = n ∧ (∀ t ∈ s, ∃ a, t.r = [a] ∧ ∀ j, coeff t.c j = val (bit h a j)) ∧
  (∀ i, total s (fun t => hits t.r i) = 1)

theorem integerToTarget {n : Nat} {h : M n} {s : State n} (m : IntegerTarget h s) :
    Target h s := by
  refine ⟨m.1, ?_, m.2.2⟩
  intro t ht
  obtain ⟨a, ha, he⟩ := m.2.1 t ht
  exact ⟨a, ha, (exactIff h a t.c).mpr he⟩

theorem targetRowErr {n : Nat} {h : M n} {s : State n} (tgt : Target h s) (i : I n) :
    total s (fun t => hits t.r i) = 1 ∧ ∀ t ∈ s, t.r.length = 1 := by
  refine ⟨tgt.2.2 i, fun t ht => by
    obtain ⟨a, ha, _⟩ := tgt.2.1 t ht
    simp [ha]⟩

theorem targetCellSplit {n : Nat} {h : M n} {s : State n} (tgt : Target h s) (i j : I n) :
    tally s (visit i j) = 1 + 2 * tally s (cellMiss h i j) := by
  have existsRow : ∃ t ∈ s, hits t.r i = 1 := by
    have eq := tgt.2.2 i
    by_cases ex : ∃ t ∈ s, hits t.r i ≠ 0
    · obtain ⟨t, ht, hne⟩ := ex
      have le := term s (fun u => hits u.r i) ht
      exact ⟨t, ht, by omega⟩
    · have all0 : total s (fun t => hits t.r i) = 0 :=
        zeros (fun t ht => by
          apply Classical.byContradiction
          intro hne; exact ex ⟨t, ht, hne⟩)
      omega
  obtain ⟨t0, ht0, h1⟩ := existsRow
  obtain ⟨a0, ha0, hex0⟩ := tgt.2.1 t0 ht0
  have ha0i : a0.1 = i := by
    rw [ha0] at h1
    simp [hits] at h1
    exact h1
  obtain ⟨pre, post, hs⟩ := List.mem_iff_append.mp ht0
  have rest0 : ∀ t ∈ pre ++ post, hits t.r i = 0 := by
    intro t ht
    have eq := tgt.2.2 i
    rw [hs, app, cons, h1] at eq
    have le := term (pre ++ post) (fun u => hits u.r i) ht
    rw [app] at le
    omega
  have vEq : tally s (visit i j) = t0.pay (visit i j) := by
    rw [show tally s (visit i j) = total (pre ++ t0 :: post) (fun t => t.pay (visit i j)) by rw [hs]; rfl]
    rw [app, cons]
    have z : ∀ l : List (Panel n), (∀ t ∈ l, hits t.r i = 0) → total l (fun t => t.pay (visit i j)) = 0 :=
      fun l hl => zeros (fun t ht => by rw [visits, hl t ht, Nat.zero_mul])
    rw [z pre (fun t ht => rest0 t (by simp [ht])), z post (fun t ht => rest0 t (by simp [ht]))]
    omega
  have mEq : tally s (cellMiss h i j) = t0.pay (cellMiss h i j) := by
    rw [show tally s (cellMiss h i j) = total (pre ++ t0 :: post) (fun t => t.pay (cellMiss h i j)) by rw [hs]; rfl]
    rw [app, cons]
    have z : ∀ l : List (Panel n), (∀ t ∈ l, hits t.r i = 0) → total l (fun t => t.pay (cellMiss h i j)) = 0 :=
      fun l hl => zeros (fun t ht => by
        have le : t.pay (cellMiss h i j) ≤ t.pay (visit i j) := by
          have := visitSplit h t i j; omega
        rw [visits, hl t ht, Nat.zero_mul] at le
        omega)
    rw [z pre (fun t ht => rest0 t (by simp [ht])), z post (fun t ht => rest0 t (by simp [ht]))]
    omega
  rw [vEq, mEq, visits, h1, Nat.one_mul]
  have payEq : t0.pay (cellMiss h i j) = total t0.c (byCol h j a0) := by
    unfold Panel.pay cellMiss byCol
    rw [ha0]
    simp [pin, ha0i]
  rw [payEq]
  exact hex0 j

theorem targetRowWidth {n : Nat} {h : M n} {s : State n} (tgt : Target h s)
    {t : Panel n} (ht : t ∈ s) :
    ∃ a, t.r = [a] ∧ t.c.length = n + 2 * t.pay (miss h) := by
  obtain ⟨a, ha, hex⟩ := tgt.2.1 t ht
  refine ⟨a, ha, ?_⟩
  have h1 : total (U n) (hits t.c) = total (U n) (fun j => 1 + 2 * total t.c (byCol h j a)) := by
    apply congrArg (total (U n))
    funext j
    exact hex j
  rw [mass, plus, totalConst, lengthU, scale, swap] at h1
  have h2 : total t.c (fun y => total (U n) (fun j => byCol h j a y)) = t.pay (miss h) := by
    unfold Panel.pay
    rw [ha]
    simp only [cons, nil, Nat.add_zero]
    apply congrArg (total t.c)
    funext y
    have e : (fun j => byCol h j a y) = fun j => miss h a y * (if y.1 = j then 1 else 0) := by
      funext j; unfold byCol pin; exact Nat.mul_comm _ _
    rw [e, scale, oneIndex, Nat.mul_one]
  rw [h2] at h1
  omega

theorem tallyRowSplit {n : Nat} (h : M n) (s : State n) :
    total (U n) (fun i => tally s (byRow h i)) = tally s (miss h) := by
  unfold tally
  rw [swap]
  apply congrArg (total s)
  funext t
  unfold Panel.pay
  rw [swap]
  apply congrArg (total t.r)
  funext x
  rw [swap]
  apply congrArg (total t.c)
  funext y
  have e : (fun i => byRow h i x y) = fun i => miss h x y * (if x.1 = i then 1 else 0) := by
    funext i; unfold byRow pin; rw [Nat.mul_comm]
  rw [e, scale, oneIndex, Nat.mul_one]

theorem tallyColSplit {n : Nat} (h : M n) (s : State n) :
    total (U n) (fun j => tally s (byCol h j)) = tally s (miss h) := by
  unfold tally
  rw [swap]
  apply congrArg (total s)
  funext t
  unfold Panel.pay
  rw [swap]
  apply congrArg (total t.r)
  funext x
  rw [swap]
  apply congrArg (total t.c)
  funext y
  have e : (fun j => byCol h j x y) = fun j => miss h x y * (if y.1 = j then 1 else 0) := by
    funext j; unfold byCol pin; rw [Nat.mul_comm]
  rw [e, scale, oneIndex, Nat.mul_one]

theorem tallyRowCellSplit {n : Nat} (h : M n) (s : State n) (i : I n) :
    total (U n) (fun j => tally s (cellMiss h i j)) = tally s (byRow h i) := by
  unfold tally
  rw [swap]
  apply congrArg (total s)
  funext t
  unfold Panel.pay
  rw [swap]
  apply congrArg (total t.r)
  funext x
  rw [swap]
  apply congrArg (total t.c)
  funext y
  have e : (fun j => cellMiss h i j x y) = fun j => byRow h i x y * (if y.1 = j then 1 else 0) := by
    funext j; unfold cellMiss byRow pin
    rw [Nat.mul_assoc, Nat.mul_comm (if y.1 = j then 1 else 0), ← Nat.mul_assoc]
  rw [e, scale, oneIndex, Nat.mul_one]

theorem tallyColCellSplit {n : Nat} (h : M n) (s : State n) (j : I n) :
    total (U n) (fun i => tally s (cellMiss h i j)) = tally s (byCol h j) := by
  unfold tally
  rw [swap]
  apply congrArg (total s)
  funext t
  unfold Panel.pay
  rw [swap]
  apply congrArg (total t.r)
  funext x
  rw [swap]
  apply congrArg (total t.c)
  funext y
  have e : (fun i => cellMiss h i j x y) = fun i => byCol h j x y * (if x.1 = i then 1 else 0) := by
    funext i; unfold cellMiss byCol pin
    rw [Nat.mul_comm (if x.1 = i then 1 else 0), Nat.mul_assoc,
        Nat.mul_comm (if x.1 = i then 1 else 0), ← Nat.mul_assoc]
  rw [e, scale, oneIndex, Nat.mul_one]

theorem transfer {n : Nat} {s z : State n}
    (he : ∀ q, Stable q → tally s q = tally z q) :
    ∀ q, Stable q → tally z q = tally s q := fun q hq => (he q hq).symm

theorem tallyTr {n : Nat} (h : M n) {s sT : State n}
    (he : ∀ q, Stable q → tally sT (fun x y => q y x) = tally s q) :
    tally sT (miss (tr h)) = tally s (miss h) ∧
    (∀ i, tally sT (byRow (tr h) i) = tally s (byCol h i)) ∧
    (∀ j, tally sT (byCol (tr h) j) = tally s (byRow h j)) ∧
    (∀ i j, tally sT (cellMiss (tr h) j i) = tally s (cellMiss h i j)) := by
  have sym : ∀ a b c : Bool, d (a ^^ b) c = d (a ^^ c) b := by decide
  have em : (fun x y => miss h y x) = miss (tr h) := by
    funext x y; unfold miss bit tr; exact (sym (h y.1 x.1) y.2 x.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := he (miss h) (stableMiss h); rwa [em] at this
  · intro i
    have := he (byCol h i) (stableByCol h i)
    have ec : (fun x y => byCol h i y x) = byRow (tr h) i := by
      funext x y; unfold byCol byRow miss bit tr; rw [sym (h y.1 x.1) y.2 x.2]
    rwa [ec] at this
  · intro j
    have := he (byRow h j) (stableByRow h j)
    have er : (fun x y => byRow h j y x) = byCol (tr h) j := by
      funext x y; unfold byRow byCol miss bit tr; rw [sym (h y.1 x.1) y.2 x.2]
    rwa [er] at this
  · intro i j
    have := he (cellMiss h i j) (stableCellMiss h i j)
    have ecm : (fun x y => cellMiss h i j y x) = cellMiss (tr h) j i := by
      funext x y; unfold cellMiss miss bit tr
      rw [sym (h y.1 x.1) y.2 x.2, Nat.mul_comm (pin i y) (pin j x)]
    rwa [ecm] at this

end S07
