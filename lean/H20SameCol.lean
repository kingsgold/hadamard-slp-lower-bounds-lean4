import H20Capacity
import H20SameColPrices

set_option autoImplicit false
namespace H20SameCol

open S07

def dupOK (d d1 d2 : Nat) : Bool :=
  match d with
  | 0 => d1 == 0 && d2 == 0
  | 1 => (d1 == 1 && d2 == 0) || (d1 == 0 && d2 == 1) || (d1 == 0 && d2 == 0)
  | 2 => (d1 == 2 && d2 == 0) || (d1 == 0 && d2 == 2) || (d1 == 1 && d2 == 0) || (d1 == 0 && d2 == 1)
  | _ => false

def legal (w k b dup : Nat) : Bool :=
  decide (1 ≤ w ∧ w ≤ 22 ∧ 1 ≤ k ∧ k ≤ 12 ∧ b ≤ 2 ∧ b ≤ k ∧ dup ≤ 2 ∧
    (w = 1 → dup = 0) ∧
    (2 ≤ w → dup = 0 → k ≤ cap20 w + b ∧ (k = 1 ∨ w ≤ cap20 k + b)) ∧
    (2 ≤ w → 1 ≤ dup → k ≤ 2 ∧ 1 + dup ≤ w ∧ (dup = 2 → k ≤ b) ∧ (k = 2 → w ≤ 11 + dup)))

def each (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

def testState (w k b dup : Nat) : Bool := !legal w k b dup ||
    (each w fun a => each (b + 1) fun e => each 3 fun d1 => each 3 fun d2 =>
      !(dupOK dup d1 d2 && legal a k e d1 && legal (w - a) k (b - e) d2) ||
        decide (price w k b dup ≤ 12 + price a k e d1 + price (w - a) k (b - e) d2)) &&
    (each k fun i => each (b + 1) fun e =>
      !(legal w i e dup && legal w (k - i) (b - e) dup) ||
        decide (price w i e dup + price w (k - i) (b - e) dup ≤ price w k b dup))

def testWidth (w : Nat) : Bool :=
  each 13 fun k => each 3 fun b => each 3 (testState w k b)

theorem each_get {n : Nat} {p : Nat → Bool} (h : each n p = true) {i : Nat} (hi : i < n) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
theorem tableOK_0 : each 8 testWidth = true := by decide +kernel
theorem tableOK_1 : ((List.range 8).map (· + 8)).all testWidth = true := by decide +kernel
theorem tableOK_2 : ((List.range 7).map (· + 16)).all testWidth = true := by decide +kernel

theorem widthOK {w : Nat} (hw : w ≤ 22) : testWidth w = true := by
  by_cases h0 : w < 8
  · exact each_get tableOK_0 h0
  by_cases h1 : w < 16
  · have hm : w ∈ (List.range 8).map (· + 8) :=
      List.mem_map.mpr ⟨w - 8, List.mem_range.mpr (by omega), by omega⟩
    exact List.all_eq_true.mp tableOK_1 w hm
  · have hm : w ∈ (List.range 7).map (· + 16) :=
      List.mem_map.mpr ⟨w - 16, List.mem_range.mpr (by omega), by omega⟩
    exact List.all_eq_true.mp tableOK_2 w hm

theorem stepOK {w k b dup : Nat} (p : legal w k b dup = true) :
    testState w k b dup = true := by
  have := p
  simp only [legal, decide_eq_true_eq] at this
  exact each_get (each_get (each_get (widthOK this.2.1) (i := k) (by omega))
    (i := b) (by omega)) (i := dup) (by omega)

theorem splitOK {a z k e d dup d1 d2 : Nat}
    (p : legal (a + z) k (e + d) dup = true)
    (hd : dupOK dup d1 d2 = true)
    (l : legal a k e d1 = true) (r : legal z k d d2 = true) :
    price (a + z) k (e + d) dup ≤ 12 + price a k e d1 + price z k d d2 := by
  have h := stepOK p
  simp only [testState, p, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have rr := r
  simp only [legal, decide_eq_true_eq] at rr
  have hd_le : d1 ≤ 2 := by
    have ll := l; simp only [legal, decide_eq_true_eq] at ll; exact ll.2.2.2.2.2.2.1
  have t := each_get (each_get (each_get (each_get h.1 (i := a) (by omega))
    (i := e) (by omega)) (i := d1) (by omega)) (i := d2) (by omega)
  have e1 : a + z - a = z := by omega
  have e2 : e + d - e = d := by omega
  rw [e1, e2] at t
  simpa [hd, l, r] using t

theorem mergeOK {w i j e d dup : Nat}
    (p : legal w (i + j) (e + d) dup = true)
    (l : legal w i e dup = true) (r : legal w j d dup = true) :
    price w i e dup + price w j d dup ≤ price w (i + j) (e + d) dup := by
  have h := stepOK p
  simp only [testState, p, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have rr := r
  simp only [legal, decide_eq_true_eq] at rr
  have t := each_get (each_get h.2 (i := i) (by omega)) (i := e) (by omega)
  have e1 : i + j - i = j := by omega
  have e2 : e + d - e = d := by omega
  rw [e1, e2] at t
  simpa [l, r] using t

theorem zeroPrice (k b dup : Nat) : price 1 k b dup = 0 := by
  change (0 >>> (8 * (k - 1))) &&& 255 = 0
  rw [Nat.zero_shiftRight, Nat.zero_and]

def dupOf (j0 : I 20) (c : Wire 20) : Nat := min 2 (hits c j0 - 1)
def cost (h : M 20) (j0 : I 20) (t : Panel 20) : Nat :=
  price t.c.length t.r.length (t.pay (miss h)) (dupOf j0 t.c)
def bill (h : M 20) (j0 : I 20) (s : State 20) : Nat := total s (cost h j0)

def ColMask (j0 : I 20) (m : I 20 → I 20 → Nat) : Prop :=
  (∀ i, total (U 20) (m i) ≤ 1) ∧
  (∀ j, j ≠ j0 → ∀ i, m i j = 0) ∧
  total (U 20) (fun i => m i j0) ≤ 2

def FitsCol (h : M 20) (j0 : I 20) (m : I 20 → I 20 → Nat) (p : Q 20 → Nat) : Prop :=
  p (miss h) ≤ 2 ∧ (∀ i, p (byRow h i) ≤ 1) ∧
  (∀ j, j ≠ j0 → p (byCol h j) = 0) ∧
  (∀ i j, p (visit i j) ≤ 1 + 2 * m i j) ∧
  (∀ i j, p (cellHit h i j) ≤ 1 + m i j)

theorem dupSplitOK {j0 : I 20} {x y : Wire 20} (h3 : hits (x ++ y) j0 ≤ 3) :
    dupOK (dupOf j0 (x ++ y)) (dupOf j0 x) (dupOf j0 y) = true := by
  have he : hits (x ++ y) j0 = hits x j0 + hits y j0 := app x y _
  unfold dupOf
  rw [he] at h3 ⊢
  generalize hx : hits x j0 = a
  generalize hy : hits y j0 = b
  rw [hx, hy] at h3
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ‹a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3› with rfl | rfl | rfl | rfl <;>
  rcases ‹b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3› with rfl | rfl | rfl | rfl <;>
  first | omega | decide

theorem budgetRows {h : M 20} {r c : List (S 20)}
    (hb : ∀ i, (Panel.mk r c).pay (byRow h i) ≤ 1) : err h r c ≤ r.length := by
  have bound : ∀ a ∈ r, total c (miss h a) ≤ 1 := by
    intro a ha
    have e := term r (fun x => total c (byRow h a.1 x)) ha
    have := Nat.le_trans e (hb a.1)
    have he : byRow h a.1 a = miss h a := by funext y; simp [byRow, pin]
    rw [he] at this; exact this
  clear hb
  induction r with
  | nil => simp [err]
  | cons a r ih =>
    specialize ih (fun x hx => bound x (by simp [hx]))
    have := bound a (by simp)
    change total c (miss h a) + err h r c ≤ r.length + 1
    omega

theorem simpleR {j0 : I 20} {m : I 20 → I 20 → Nat} {r c : List (S 20)}
    (hm : ColMask j0 m) (hp : ∀ i j, hits r i * hits c j ≤ 1 + 2 * m i j)
    (hw : 2 ≤ c.length) : Simple r := by
  intro i
  by_cases hr : 2 ≤ hits r i
  · have small : ∀ j, hits c j ≤ m i j := fun j => by
      have low := Nat.mul_le_mul_right (hits c j) hr
      have high := Nat.le_trans low (hp i j); omega
    have len := Nat.le_trans (mono (U 20) small) (hm.1 i)
    rw [mass] at len; omega
  · omega

theorem colHitsLe3 {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} {t : Panel 20}
    (hm : ColMask j0 m) (hf : FitsCol h j0 m t.pay) (hr : 0 < t.r.length) :
    hits t.c j0 ≤ 3 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hr
  have hp := positive hx
  have q := hf.2.2.2.1 x.1 j0
  rw [visits] at q
  change hits t.r x.1 * hits t.c j0 ≤ 1 + 2 * m x.1 j0 at q
  have h1 := hm.1 x.1
  have h2 := term (U 20) (m x.1) (List.mem_finRange j0)
  have m1 : m x.1 j0 ≤ 1 := by omega
  have : 1 * hits t.c j0 ≤ hits t.r x.1 * hits t.c j0 := Nat.mul_le_mul_right _ hp
  omega

theorem widthBound {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} {t : Panel 20}
    (hm : ColMask j0 m) (hf : FitsCol h j0 m t.pay) (hr : 0 < t.r.length) :
    t.c.length ≤ 22 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hr
  have hp := positive hx
  have e (j : I 20) : hits t.c j ≤ 1 + 2 * m x.1 j := by
    have q := hf.2.2.2.1 x.1 j; rw [visits] at q
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) q
  have u := mono (U 20) e
  rw [mass, plus, totalConst, lengthU, scale] at u
  have b := hm.1 x.1; omega

theorem panelLaw {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} (hh : Had 20 10 h)
    (hm : ColMask j0 m) (t : Panel 20) (fit : FitsCol h j0 m t.pay)
    (pw : 1 ≤ t.c.length) (pk : 1 ≤ t.r.length) (tiny : t.c.length = 1 → t.r.length ≤ 12) :
    legal t.c.length t.r.length (t.pay (miss h)) (dupOf j0 t.c) = true := by
  have wle := widthBound hm fit pk
  have c0le := colHitsLe3 hm fit pk
  rcases t with ⟨r, c⟩
  obtain ⟨totalB, rows, otherCols, rect, hitsB⟩ := fit
  simp only [visits] at rect
  change err h r c ≤ 2 at totalB
  have br := budgetRows rows
  have dup_le : dupOf j0 c ≤ 2 := by unfold dupOf; omega
  have w1_dup : c.length = 1 → dupOf j0 c = 0 := by
    intro hw
    have : hits c j0 ≤ c.length := by have := filterLenAdd c j0; omega
    unfold dupOf; omega
  have otherColLe1 : ∀ j, j ≠ j0 → hits c j ≤ 1 := by
    intro j hj
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos pk
    have hp := positive hx
    have q := rect x.1 j
    have m0 := hm.2.1 j hj x.1
    have : 1 * hits c j ≤ hits r x.1 * hits c j := Nat.mul_le_mul_right _ hp
    omega
  have clean_other : ∀ j, j ≠ j0 → ∀ y ∈ c, y.1 = j → ∀ x ∈ r, bit h x j = y.2 := by
    intro j hj y hy hyj x hx
    have cz := otherCols j hj
    change total r (fun a => total c (byCol h j a)) = 0 at cz
    have e1 := term r (fun a => total c (byCol h j a)) hx
    have e2 := term c (byCol h j x) hy
    have hz : byCol h j x y = 0 := Nat.eq_zero_of_le_zero (by omega)
    unfold byCol pin miss d at hz
    simp only [hyj, ↓reduceIte, Nat.one_mul] at hz
    by_cases eq : bit h x j = y.2
    · exact eq
    · simp [eq] at hz
  have hdup0 : 2 ≤ c.length → dupOf j0 c = 0 →
      r.length ≤ cap20 c.length + err h r c ∧
      (r.length = 1 ∨ c.length ≤ cap20 r.length + err h r c) := by
    intro wc hd0
    have c01 : hits c j0 ≤ 1 := by unfold dupOf at hd0; omega
    have sr := simpleR hm rect wc
    have sc : Simple c := fun j => by
      by_cases hj : j = j0
      · subst hj; exact c01
      · exact otherColLe1 j hj
    refine ⟨damagedCap20 hh sr sc wc, ?_⟩
    by_cases wr : 2 ≤ r.length
    · right
      have dt := damagedCap20 (h := tr h) ⟨hh.2, hh.1⟩ sc sr wr
      rw [err_tr] at dt; exact dt
    · left; dsimp only at pk; omega
  have hdup1 : 2 ≤ c.length → 1 ≤ dupOf j0 c →
      r.length ≤ 2 ∧ 1 + dupOf j0 c ≤ c.length ∧
      (dupOf j0 c = 2 → r.length ≤ err h r c) ∧
      (r.length = 2 → c.length ≤ 11 + dupOf j0 c) := by
    intro wc hd1
    have c0ge2 : 2 ≤ hits c j0 := by unfold dupOf at hd1; omega
    have sr := simpleR hm rect wc
    have r_in_m : ∀ a ∈ r, 1 ≤ m a.1 j0 := fun a ha => by
      have q := rect a.1 j0
      have pa := positive ha
      have : 2 ≤ hits r a.1 * hits c j0 := Nat.mul_le_mul pa c0ge2
      omega
    have rle2 : r.length ≤ 2 :=
      Nat.le_trans (support sr (fun i => m i j0) r_in_m) hm.2.2
    refine ⟨rle2, ?_, ?_, ?_⟩
    · have hfl := filterLenAdd c j0
      have : hits c j0 ≤ c.length := by omega
      unfold dupOf; omega
    · intro hd2
      have c0eq3 : hits c j0 = 3 := by unfold dupOf at hd2; dsimp only at c0le; omega
      have rowErr : ∀ a ∈ r, 1 ≤ total c (miss h a) := fun a ha => by
        have sp := visitSplit h ⟨[a], c⟩ a.1 j0
        rw [visits] at sp
        have hv : hits [a] a.1 * hits c j0 = 3 := by
          have : hits [a] a.1 = 1 := by simp [hits]
          rw [this, Nat.one_mul, c0eq3]
        have hb1 := term r (fun x => total c (cellHit h a.1 j0 x)) ha
        have hb2 := Nat.le_trans hb1 (hitsB a.1 j0)
        have hma : m a.1 j0 ≤ 1 := by
          have := term (U 20) (m a.1) (List.mem_finRange j0); have := hm.1 a.1; omega
        have he1 : (Panel.mk [a] c).pay (cellHit h a.1 j0) = total c (cellHit h a.1 j0 a) := by
          simp [Panel.pay]
        have he2 : (Panel.mk [a] c).pay (cellMiss h a.1 j0) = total c (cellMiss h a.1 j0 a) := by
          simp [Panel.pay]
        have hle : total c (cellMiss h a.1 j0 a) ≤ total c (miss h a) :=
          mono c (fun y => by
            unfold cellMiss pin
            simp only [↓reduceIte, Nat.one_mul]
            split <;> omega)
        rw [hv, he1, he2] at sp
        omega
      have gen : ∀ l : List (S 20), (∀ a ∈ l, 1 ≤ total c (miss h a)) → l.length ≤ err h l c := by
        intro l
        induction l with
        | nil => intro _; simp [err]
        | cons a l ih =>
          intro re
          have h1 := re a (by simp)
          have h2 := ih (fun x hx => re x (by simp [hx]))
          change l.length + 1 ≤ total c (miss h a) + err h l c
          omega
      exact gen r rowErr
    · intro hr2
      let c' := c.filter (fun y => y.1 != j0)
      have hc'_len : c'.length + hits c j0 = c.length := filterLenAdd c j0
      have hc'_simple : Simple c' := fun j => by
        by_cases hj : j = j0
        · subst hj; rw [hitsFilterSelf]; omega
        · rw [hitsFilterEq c j0 j hj]; exact otherColLe1 j hj
      have hf' : Flat h r c' := fun a ha y hy => by
        have hne : y.1 ≠ j0 := by
          have := (List.mem_filter.mp hy).2; simpa using this
        exact clean_other y.1 hne y (List.mem_filter.mp hy).1 rfl a ha
      have hdup_eq : hits c j0 = 1 + dupOf j0 c := by
        unfold dupOf; dsimp only at c0le; omega
      have m2 := match2_20 hh.1 sr hc'_simple hf' (by omega)
      omega
  dsimp only at pw pk tiny wle c0le ⊢
  simp only [legal, decide_eq_true_eq]
  have := cap20Limit r.length
  have := cap20Limit c.length
  refine ⟨pw, wle, pk, ?_, totalB, br, dup_le, w1_dup, hdup0, hdup1⟩
  by_cases wc : 2 ≤ c.length
  · by_cases hd : dupOf j0 c = 0
    · have h1 := (hdup0 wc hd).1; omega
    · have h1 := (hdup1 wc (by omega)).1; omega
  · have hc1 : c.length = 1 := by omega
    exact tiny hc1

theorem fitsTransfer {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} {s z : State 20}
    (hf : FitsCol h j0 m (tally s)) (he : ∀ q, Stable q → tally s q = tally z q) :
    FitsCol h j0 m (tally z) := by
  obtain ⟨u, a, b, c, d'⟩ := hf
  refine ⟨by rw [← he _ (stableMiss h)]; exact u,
    fun i => by rw [← he _ (stableByRow h i)]; exact a i,
    fun j hj => by rw [← he _ (stableByCol h j)]; exact b j hj,
    fun i j => by rw [← he _ (stableVisit i j)]; exact c i j,
    fun i j => by rw [← he _ (stableCellHit h i j)]; exact d' i j⟩

theorem fitsPart {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} {s : State 20}
    (hf : FitsCol h j0 m (tally s)) {x : Panel 20} (hx : x ∈ s) :
    FitsCol h j0 m x.pay := by
  have sub (q : Q 20) : x.pay q ≤ tally s q := term s (fun t => t.pay q) hx
  obtain ⟨u, a, b, c, d'⟩ := hf
  exact ⟨Nat.le_trans (sub _) u, fun i => Nat.le_trans (sub _) (a i),
    fun j hj => Nat.eq_zero_of_le_zero (by have := sub (byCol h j); have := b j hj; omega),
    fun i j => Nat.le_trans (sub _) (c i j),
    fun i j => Nat.le_trans (sub _) (d' i j)⟩

theorem dupChange {h : M 20} {j0 : I 20} {x y : Panel 20}
    (hr : 0 < x.r.length) (uses : x.r.length = y.r.length)
    (paths : ∀ q, Stable q → x.pay q = y.pay q) :
    dupOf j0 x.c = dupOf j0 y.c := by
  have e1 := colSplit h x j0
  have e2 := colSplit h y j0
  have heq : x.r.length * hits x.c j0 = x.r.length * hits y.c j0 := by
    rw [← e1, paths (colHit h j0) (stableColHit h j0),
        paths (byCol h j0) (stableByCol h j0), e2, ← uses]
  have : hits x.c j0 = hits y.c j0 := Nat.eq_of_mul_eq_mul_left hr heq
  unfold dupOf; rw [this]

def PosRows (s : State 20) : Prop := ∀ t ∈ s, 0 < t.r.length

theorem account {h : M 20} {j0 : I 20} {m : I 20 → I 20 → Nat} (hh : Had 20 10 h)
    (hm : ColMask j0 m) {s : State 20} {g : Nat} (run : Run s g)
    (fit : FitsCol h j0 m (tally s)) (pos : PosRows s) :
    bill h j0 s ≤ 12 * g := by
  induction run with
  | done leaf =>
    exact Nat.le_of_eq (zeros (fun t ht => by simp only [cost, leaf t ht, zeroPrice]))
  | reorder same _ ih =>
    rw [show bill h j0 _ = bill h j0 _ from permTotal same (cost h j0)]
    exact ih (fitsTransfer fit (fun q _ => permTotal same (fun t => t.pay q)))
      (fun t ht => pos t (same.symm.subset ht))
  | @change x y s g width uses paths _ ih =>
    have hx : 0 < x.r.length := pos x (by simp)
    have hdup := dupChange (h := h) (j0 := j0) hx uses paths
    have hmiss := paths (miss h) (stableMiss h)
    specialize ih (fitsTransfer fit (fun q hq => by simp only [tally, cons, paths q hq]))
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact pos t (by simp [ht]))
    simp only [bill, cons, cost] at ih ⊢
    rw [width, uses, hmiss, hdup]
    exact ih
  | @share r t c s g a b d' _ ih =>
    have after : FitsCol h j0 m (tally (⟨r ++ t, c⟩ :: s)) := fitsTransfer fit (fun q _ => by
      simp only [tally, cons, payR, Nat.add_assoc])
    have posA : PosRows (⟨r ++ t, c⟩ :: s) := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · simp; omega
      · exact pos u (by simp [hu])
    have pay : cost h j0 ⟨r, c⟩ + cost h j0 ⟨t, c⟩ ≤ cost h j0 ⟨r ++ t, c⟩ := by
      by_cases e : c.length = 1
      · simp only [cost, e, zeroPrice]; omega
      have all := panelLaw hh hm ⟨r ++ t, c⟩ (fitsPart after (by simp)) d' (by simp; omega) (by simp; omega)
      have left := panelLaw hh hm ⟨r, c⟩ (fitsPart fit (by simp)) d' a (by simp; omega)
      have right := panelLaw hh hm ⟨t, c⟩ (fitsPart fit (by simp)) d' b (by simp; omega)
      simp only [cost, List.length_append, payR] at all ⊢
      exact mergeOK all left right
    specialize ih after posA
    simp only [bill, cons] at ih ⊢
    omega
  | @gate r x y s g a b d' _ ih =>
    have after : FitsCol h j0 m (tally (⟨r, x⟩ :: ⟨r, y⟩ :: s)) := fitsTransfer fit (fun q _ => by
      simp only [tally, cons, payC, Nat.add_assoc])
    have posA : PosRows (⟨r, x⟩ :: ⟨r, y⟩ :: s) := fun u hu => by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact a
      · exact a
      · exact pos u (by simp [hu])
    have pay : cost h j0 ⟨r, x ++ y⟩ ≤ 12 + cost h j0 ⟨r, x⟩ + cost h j0 ⟨r, y⟩ := by
      have all := panelLaw hh hm ⟨r, x ++ y⟩ (fitsPart fit (by simp)) (by simp; omega) a (by simp; omega)
      have small : r.length ≤ 12 := by
        have e := all; simp only [legal, decide_eq_true_eq] at e; exact e.2.2.2.1
      have left := panelLaw hh hm ⟨r, x⟩ (fitsPart after (by simp)) b a (fun _ => small)
      have right := panelLaw hh hm ⟨r, y⟩ (fitsPart after (by simp)) d' a (fun _ => small)
      have h3 := colHitsLe3 hm (fitsPart fit (show (⟨r, x ++ y⟩ : Panel 20) ∈ _ from by simp)) a
      have hd := dupSplitOK (j0 := j0) h3
      simp only [cost, List.length_append, payC] at all ⊢
      exact splitOK all hd left right
    specialize ih after posA
    simp only [bill, cons] at ih ⊢
    omega
  | extra _ ih => specialize ih fit pos; omega

theorem rootClean : price 20 1 0 0 = 60 := by decide +kernel
theorem rootDirty : price 22 1 1 2 = 57 := by decide +kernel

def SameCol (h : M 20) (j0 : I 20) (s : State 20) : Prop :=
  tally s (miss h) ≤ 2 ∧
  (∀ i, tally s (byRow h i) ≤ 1) ∧
  (∀ j, j ≠ j0 → tally s (byCol h j) = 0)

theorem sameCol100 {h : M 20} {j0 : I 20} {s : State 20} {g : Nat}
    (hh : Had 20 10 h) (tgt : Target h s) (sc : SameCol h j0 s) (run : Run s g) :
    100 ≤ g := by
  let m : I 20 → I 20 → Nat := fun i j => tally s (cellMiss h i j)
  have hm : ColMask j0 m := by
    refine ⟨fun i => by rw [tallyRowCellSplit h s i]; exact sc.2.1 i,
      fun j hj i => ?_,
      by rw [tallyColCellSplit h s j0]
         exact Nat.le_trans (term (U 20) (fun c => tally s (byCol h c)) (List.mem_finRange j0))
           (by rw [tallyColSplit]; exact sc.1)⟩
    have h0 := sc.2.2 j hj
    have le := term (U 20) (fun r => tally s (cellMiss h r j)) (List.mem_finRange i)
    rw [tallyColCellSplit h s j] at le
    change tally s (cellMiss h i j) = 0
    omega
  have hcellHit : ∀ i j, tally s (cellHit h i j) ≤ 1 + m i j := fun i j => by
    have sp : tally s (cellHit h i j) + tally s (cellMiss h i j) = tally s (visit i j) := by
      unfold tally; rw [← plus]; congr 1; funext t; exact visitSplit h t i j
    have eq := targetCellSplit tgt i j
    change tally s (cellHit h i j) ≤ 1 + tally s (cellMiss h i j)
    omega
  have fit : FitsCol h j0 m (tally s) :=
    ⟨sc.1, sc.2.1, sc.2.2, fun i j => Nat.le_of_eq (targetCellSplit tgt i j), hcellHit⟩
  have pos : PosRows s := fun t ht => by
    obtain ⟨a, ha, _⟩ := tgt.2.1 t ht; simp [ha]
  have up := account hh hm run fit pos
  have rowB : ∀ t ∈ s, 60 ≤ cost h j0 t + 3 * t.pay (miss h) := by
    intro t ht
    obtain ⟨a, ha, hw⟩ := targetRowWidth tgt ht
    obtain ⟨a', ha', hex⟩ := tgt.2.1 t ht
    have haeq : a = a' := by rw [ha] at ha'; exact (List.cons.inj ha').1
    subst haeq
    have le1 : t.pay (miss h) ≤ 1 := by
      have e := term s (fun u => u.pay (byRow h a.1)) ht
      have h1 := Nat.le_trans e (sc.2.1 a.1)
      have he : t.pay (byRow h a.1) = t.pay (miss h) := by
        unfold Panel.pay byRow; rw [ha]; simp [pin]
      rwa [he] at h1
    have hcm : t.pay (miss h) = total t.c (byCol h j0 a) := by
      have e1 : t.pay (miss h) = total (U 20) (fun j => t.pay (byCol h j)) := by
        simpa [tally] using (tallyColSplit h [t]).symm
      rw [e1]
      have pick : ∀ j, j ≠ j0 → t.pay (byCol h j) = 0 := fun j hj => by
        have hle := term s (fun u => u.pay (byCol h j)) ht
        have hz := sc.2.2 j hj
        unfold tally at hz
        exact Nat.eq_zero_of_le_zero (by omega)
      have e2 : (fun j => t.pay (byCol h j)) = fun j => t.pay (byCol h j0) * (if j0 = j then 1 else 0) := by
        funext j; by_cases hj : j = j0
        · subst hj; simp
        · have hj' : j0 ≠ j := fun e => hj e.symm
          simp [hj', pick j hj]
      rw [e2, scale, oneIndex, Nat.mul_one]
      unfold Panel.pay byCol; rw [ha]; simp
    have hcj0 : hits t.c j0 = 1 + 2 * t.pay (miss h) := by
      rw [hex j0, ← hcm]
    by_cases z : t.pay (miss h) = 0
    · simp only [cost, hw, ha, List.length_singleton, z, dupOf, hcj0, Nat.mul_zero, Nat.add_zero,
        show min 2 (1 - 1) = 0 from rfl]
      rw [rootClean]; omega
    · have o : t.pay (miss h) = 1 := by omega
      simp only [cost, hw, ha, List.length_singleton, o, dupOf, hcj0, Nat.mul_one,
        show (20 + 2 : Nat) = 22 from rfl, show min 2 (1 + 2 - 1) = 2 from rfl]
      rw [rootDirty]; omega
  have low : 60 * s.length ≤ bill h j0 s + 3 * tally s (miss h) := by
    have gen : ∀ l : List (Panel 20), (∀ t ∈ l, 60 ≤ cost h j0 t + 3 * t.pay (miss h)) →
        60 * l.length ≤ bill h j0 l + 3 * tally l (miss h) := by
      intro l
      induction l with
      | nil => intro _; simp [bill, tally]
      | cons t l ih =>
        intro rb
        have h1 := rb t (by simp)
        have h2 := ih (fun u hu => rb u (by simp [hu]))
        simp only [List.length_cons, bill, tally, cons] at h2 ⊢
        omega
    exact gen s rowB
  rw [tgt.1] at low
  have := sc.1
  omega

end H20SameCol
