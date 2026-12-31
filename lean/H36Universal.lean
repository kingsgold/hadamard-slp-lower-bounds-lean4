import Core
import H36Prices

set_option autoImplicit false
namespace H36

open S07

def cap36 (w : Nat) : Nat :=
  if w ≤ 2 then 18 else if w = 3 then 9 else if w = 4 then 8 else
  if w ≤ 6 then 6 else if w ≤ 8 then 4 else if w = 9 then 3 else
  if w ≤ 18 then 2 else 1

theorem flatCap36 {h : M 36} {r c : List (S 36)} (hh : Had 36 18 h)
    (hr : Simple r) (hc : Simple c) (hf : Flat h r c) (wc : 2 ≤ c.length) :
    r.length ≤ cap36 c.length := by
  have a2 := fun m => match2Gen hh.1 hr hc hf m
  have a3 := fun m => match3Gen hh.1 hr hc hf m
  have a4 := fun m => match4Gen (by decide) (by decide) hh.1 hr hc hf m
  have a5 := fun m => match5Gen hh.1 hr hc hf m
  have b2 := fun m => match2Gen hh.2 hc hr (reverseFlat hf) m
  have b3 := fun m => match3Gen hh.2 hc hr (reverseFlat hf) m
  have b4 := fun m => match4Gen (by decide) (by decide) hh.2 hc hr (reverseFlat hf) m
  have b5 := fun m => match5Gen hh.2 hc hr (reverseFlat hf) m
  unfold cap36
  repeat' first | split | omega

theorem damagedCap36 {h : M 36} {r c : List (S 36)} (hh : Had 36 18 h)
    (hr : Simple r) (hc : Simple c) (wc : 2 ≤ c.length) :
    r.length ≤ cap36 c.length + err h r c := by
  obtain ⟨rs, good, sub, sz⟩ := removeErrors h c r
  have := flatCap36 hh (fun i => Nat.le_trans (sub i) (hr i)) hc good wc
  omega

theorem cap36Limit (w : Nat) : 1 ≤ cap36 w ∧ cap36 w ≤ 18 := by
  unfold cap36
  repeat' first | split | omega

def legal (w k b : Nat) : Bool :=
  decide (1 ≤ w ∧ w ≤ 38 ∧ 1 ≤ k ∧ k ≤ 19 ∧ b ≤ 1 ∧ b ≤ k ∧ b ≤ w ∧
    (2 ≤ w → k ≤ cap36 w + b) ∧ (2 ≤ k → w ≤ cap36 k + b))

def each (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

def test (w k b : Nat) : Bool := !legal w k b ||
    (each w fun a => each (b + 1) fun e =>
      !(legal a k e && legal (w - a) k (b - e)) ||
        decide (price w k b ≤ 360 + price a k e + price (w - a) k (b - e))) &&
    (each k fun i => each (b + 1) fun e =>
      !(legal w i e && legal w (k - i) (b - e)) ||
        decide (price w i e + price w (k - i) (b - e) ≤ price w k b))

def testWidth (w : Nat) : Bool := each 20 fun k => each 2 (test w k)

theorem each_get {n : Nat} {p : Nat → Bool} (h : each n p = true) {i : Nat} (hi : i < n) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem tableOK_0 : each 20 testWidth = true := by decide +kernel
theorem tableOK_1 : ((List.range 19).map (· + 20)).all testWidth = true := by decide +kernel

theorem widthOK {w : Nat} (hw : w ≤ 38) : testWidth w = true := by
  by_cases h0 : w < 20
  · exact each_get tableOK_0 h0
  · exact List.all_eq_true.mp tableOK_1 w
      (List.mem_map.mpr ⟨w - 20, List.mem_range.mpr (by omega), by omega⟩)

theorem stepOK {w k b : Nat} (p : legal w k b = true) : test w k b = true := by
  have := p
  simp only [legal, decide_eq_true_eq] at this
  exact each_get (each_get (widthOK this.2.1) (i := k) (by omega)) (by omega)

theorem splitOK {a z k e d : Nat} (p : legal (a + z) k (e + d) = true)
    (l : legal a k e = true) (r : legal z k d = true) :
    price (a + z) k (e + d) ≤ 360 + price a k e + price z k d := by
  have h := stepOK p
  simp only [test, p, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have rr := r
  simp only [legal, decide_eq_true_eq] at rr
  have t := each_get (each_get h.1 (i := a) (by omega)) (i := e) (by omega)
  simpa [l, r] using t

theorem mergeOK {w i j e d : Nat} (p : legal w (i + j) (e + d) = true)
    (l : legal w i e = true) (r : legal w j d = true) :
    price w i e + price w j d ≤ price w (i + j) (e + d) := by
  have h := stepOK p
  simp only [test, p, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have rr := r
  simp only [legal, decide_eq_true_eq] at rr
  have t := each_get (each_get h.2 (i := i) (by omega)) (i := e) (by omega)
  simpa [l, r] using t

theorem zeroPrice (k b : Nat) : price 1 k b = 0 := by
  change (0 >>> (12 * (k - 1))) &&& 4095 = 0
  rw [Nat.zero_shiftRight, Nat.zero_and]

def cost (h : M 36) (t : Panel 36) : Nat := price t.c.length t.r.length (t.pay (miss h))
def bill (h : M 36) (s : State 36) : Nat := total s (cost h)
def Sparse (m : I 36 → I 36 → Nat) : Prop := ∀ i, total (U 36) (m i) ≤ 1
def Fits (h : M 36) (m : I 36 → I 36 → Nat) (p : Q 36 → Nat) : Prop :=
  p (miss h) ≤ 1 ∧ (∀ i, p (byRow h i) ≤ 1) ∧ (∀ i, p (byCol h i) ≤ 1) ∧
  (∀ i j, p (visit i j) ≤ 1 + 2 * m i j)

theorem budgetRows {h : M 36} {r c : List (S 36)}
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

theorem simpleR {m : I 36 → I 36 → Nat} {r c : List (S 36)} (hm : Sparse m)
    (hp : ∀ i j, hits r i * hits c j ≤ 1 + 2 * m i j) (hw : 2 ≤ c.length) :
    Simple r := by
  intro i
  by_cases hr : 2 ≤ hits r i
  · have small : ∀ j, hits c j ≤ m i j := fun j => by
      have low := Nat.mul_le_mul_right (hits c j) hr
      have high := Nat.le_trans low (hp i j); omega
    have len := Nat.le_trans (mono (U 36) small) (hm i)
    rw [mass] at len; omega
  · omega

theorem widthBound {h : M 36} {m : I 36 → I 36 → Nat} {t : Panel 36} (mx : Sparse m)
    (hf : Fits h m t.pay) (r : 0 < t.r.length) : t.c.length ≤ 38 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos r
  have hp := positive hx
  have e (j : I 36) : hits t.c j ≤ 1 + 2 * m x.1 j := by
    have q := hf.2.2.2 x.1 j; rw [visits] at q
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) q
  have u := mono (U 36) e
  rw [mass, plus, totalConst, lengthU, scale] at u
  have b := mx x.1; omega

theorem panelLaw {h : M 36} {m : I 36 → I 36 → Nat} (hh : Had 36 18 h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j))
    (t : Panel 36) (fit : Fits h m t.pay) (pw : 1 ≤ t.c.length) (pk : 1 ≤ t.r.length)
    (width : t.c.length ≤ 38) (tiny : t.c.length = 1 → t.r.length ≤ 19) :
    legal t.c.length t.r.length (t.pay (miss h)) = true := by
  rcases t with ⟨r, c⟩
  obtain ⟨totalB, rows, cols, rect⟩ := fit
  simp only [visits] at rect
  change err h r c ≤ 1 at totalB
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
      funext x y; simp only [byRow, byCol, miss, bit, tr]
      rw [sym (h x.1 y.1) y.2 x.2]
    exact (show total r (fun x => total c ((fun a b => byRow (tr h) j b a) x)) ≤ 1 by
      rw [eq]; exact cols)
  have both : 2 ≤ c.length → 2 ≤ r.length →
      r.length ≤ cap36 c.length + err h r c ∧ c.length ≤ cap36 r.length + err h r c := by
    intro wc wr
    have sr := simpleR mx rect wc
    have sc := simpleR my (r := c) (c := r) (fun i j => by rw [Nat.mul_comm]; exact rect j i) wr
    have t := damagedCap36 (h := tr h) ⟨hh.2, hh.1⟩ sc sr wr
    rw [err_tr] at t
    exact ⟨damagedCap36 hh sr sc wc, t⟩
  dsimp only at pw width pk tiny ⊢
  change err h r c ≤ c.length at bc
  change err h r c ≤ r.length at br
  simp only [legal, decide_eq_true_eq]
  have := cap36Limit r.length
  have := cap36Limit c.length
  refine ⟨pw, width, pk, ?_, totalB, br, bc, ?_, ?_⟩
  · by_cases wc : 2 ≤ c.length
    · by_cases wr : 2 ≤ r.length
      · have := (both wc wr).1; omega
      · omega
    · exact tiny (by omega)
  · intro wc
    by_cases wr : 2 ≤ r.length
    · exact (both wc wr).1
    · omega
  · intro wr
    by_cases wc : 2 ≤ c.length
    · exact (both wc wr).2
    · omega

theorem fitsTransfer {h : M 36} {m : I 36 → I 36 → Nat} {s z : State 36}
    (hf : Fits h m (tally s)) (he : ∀ q, Stable q → tally s q = tally z q) :
    Fits h m (tally z) := by
  obtain ⟨u, a, b, c⟩ := hf
  refine ⟨by rw [← he _ (stableMiss h)]; exact u,
    fun i => by rw [← he _ (stableByRow h i)]; exact a i,
    fun i => by rw [← he _ (stableByCol h i)]; exact b i,
    fun i j => by rw [← he _ (stableVisit i j)]; exact c i j⟩

theorem fitsPart {h : M 36} {m : I 36 → I 36 → Nat} {s : State 36}
    (hf : Fits h m (tally s)) {x : Panel 36} (hx : x ∈ s) : Fits h m x.pay := by
  have sub (q : Q 36) : x.pay q ≤ tally s q := term s (fun t => t.pay q) hx
  obtain ⟨u, a, b, c⟩ := hf
  exact ⟨Nat.le_trans (sub _) u, fun i => Nat.le_trans (sub _) (a i),
    fun i => Nat.le_trans (sub _) (b i), fun i j => Nat.le_trans (sub _) (c i j)⟩

theorem account {h : M 36} {m : I 36 → I 36 → Nat} (hh : Had 36 18 h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j))
    {s : State 36} {g : Nat} (run : Run s g) (fit : Fits h m (tally s)) :
    bill h s ≤ 360 * g := by
  induction run with
  | done leaf =>
    exact Nat.le_of_eq (zeros (fun t ht => by simp only [cost, leaf t ht, zeroPrice]))
  | reorder same _ ih =>
    rw [show bill h _ = bill h _ from permTotal same (cost h)]
    exact ih (fitsTransfer fit (fun q _ => permTotal same (fun t => t.pay q)))
  | change width uses paths _ ih =>
    specialize ih (fitsTransfer fit (fun q hq => by simp only [tally, cons, paths q hq]))
    simpa only [bill, cons, cost, ← width, ← uses, ← paths _ (stableMiss h)] using ih
  | @share r t c s g a b d' _ ih =>
    have after : Fits h m (tally (⟨r ++ t, c⟩ :: s)) := fitsTransfer fit (fun q _ => by
      simp only [tally, cons, payR, Nat.add_assoc])
    have pay : cost h ⟨r, c⟩ + cost h ⟨t, c⟩ ≤ cost h ⟨r ++ t, c⟩ := by
      by_cases e : c.length = 1
      · simp only [cost, e, zeroPrice]; omega
      have all := panelLaw hh mx my ⟨r ++ t, c⟩ (fitsPart after (by simp)) d' (by simp; omega)
        (widthBound mx (fitsPart after (by simp)) (by simp; omega)) (by simp; omega)
      have left := panelLaw hh mx my ⟨r, c⟩ (fitsPart fit (by simp)) d' a
        (widthBound mx (fitsPart fit (by simp)) a) (by simp; omega)
      have right := panelLaw hh mx my ⟨t, c⟩ (fitsPart fit (by simp)) d' b
        (widthBound mx (fitsPart fit (by simp)) b) (by simp; omega)
      simp only [cost, List.length_append, payR] at all ⊢
      exact mergeOK all left right
    specialize ih after
    simp only [bill, cons] at ih ⊢
    omega
  | @gate r x y s g a b d' _ ih =>
    have after : Fits h m (tally (⟨r, x⟩ :: ⟨r, y⟩ :: s)) := fitsTransfer fit (fun q _ => by
      simp only [tally, cons, payC, Nat.add_assoc])
    have pay : cost h ⟨r, x ++ y⟩ ≤ 360 + cost h ⟨r, x⟩ + cost h ⟨r, y⟩ := by
      have all := panelLaw hh mx my ⟨r, x ++ y⟩ (fitsPart fit (by simp)) (by simp; omega) a
        (widthBound mx (fitsPart fit (by simp)) a) (by simp; omega)
      have small : r.length ≤ 19 := by
        have e := all; simp only [legal, decide_eq_true_eq] at e; exact e.2.2.2.1
      have left := panelLaw hh mx my ⟨r, x⟩ (fitsPart after (by simp)) b a
        (widthBound mx (fitsPart after (by simp)) a) (fun _ => small)
      have right := panelLaw hh mx my ⟨r, y⟩ (fitsPart after (by simp)) d' a
        (widthBound mx (fitsPart after (by simp)) a) (fun _ => small)
      simp only [cost, List.length_append, payC] at all ⊢
      exact splitOK all left right
    specialize ih after
    simp only [bill, cons] at ih ⊢
    omega
  | extra _ ih => specialize ih fit; omega

theorem rootClean : price 36 1 0 = 2124 := by decide +kernel
theorem rootDirty : price 38 1 1 = 2120 := by decide +kernel

theorem integer213 {v : List (Wire 36)} {g : Nat} {h : M 36} {s : State 36}
    (hh : Had 36 18 h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (err1 : tally s (miss h) ≤ 1) : 213 ≤ g := by
  have tgt := integerToTarget matrix
  let m : I 36 → I 36 → Nat := fun i j => tally s (cellMiss h i j)
  have hrows : ∀ i, tally s (byRow h i) ≤ 1 := fun i =>
    Nat.le_trans (term (U 36) (fun r => tally s (byRow h r)) (List.mem_finRange i))
      (by rw [tallyRowSplit]; exact err1)
  have hcols : ∀ j, tally s (byCol h j) ≤ 1 := fun j =>
    Nat.le_trans (term (U 36) (fun c => tally s (byCol h c)) (List.mem_finRange j))
      (by rw [tallyColSplit]; exact err1)
  have mx : Sparse m := fun i => by rw [tallyRowCellSplit h s i]; exact hrows i
  have my : Sparse (fun j i => m i j) := fun j => by rw [tallyColCellSplit h s j]; exact hcols j
  have fit : Fits h m (tally s) := ⟨err1, hrows, hcols, fun i j => Nat.le_of_eq (targetCellSplit tgt i j)⟩
  have up := account hh mx my (reverseProgram program outputs) fit
  have low : 2124 * s.length ≤ bill h s + 4 * tally s (miss h) := by
    have rowB : ∀ t ∈ s, 2124 ≤ cost h t + 4 * t.pay (miss h) := by
      intro t ht
      obtain ⟨a, ha, hw⟩ := targetRowWidth tgt ht
      have le1 : t.pay (miss h) ≤ 1 :=
        Nat.le_trans (term s (fun u => u.pay (miss h)) ht) err1
      by_cases z : t.pay (miss h) = 0
      · simp only [cost, hw, ha, List.length_singleton, z, Nat.mul_zero, Nat.add_zero]
        rw [rootClean]; omega
      · have o : t.pay (miss h) = 1 := by omega
        simp only [cost, hw, ha, List.length_singleton, o, Nat.mul_one]
        rw [rootDirty]; omega
    clear up fit mx my hrows hcols hh program outputs matrix tgt err1 m
    induction s with
    | nil => simp [bill, tally]
    | cons t s ih =>
      have h1 := rowB t (by simp)
      have h2 := ih (fun u hu => rowB u (by simp [hu]))
      simp only [List.length_cons, bill, tally, cons] at h2 ⊢
      omega
  rw [tgt.1] at low
  omega

end H36
