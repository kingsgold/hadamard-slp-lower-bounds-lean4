import H20SingleCellTableA
import H20SingleCellTableB

set_option autoImplicit false
namespace H20SingleCell

open S07

def wo (j0 : I 20) (c : Wire 20) : Nat := (c.filter (fun y => y.1 != j0)).length

theorem woApp (j0 : I 20) (x y : Wire 20) : wo j0 (x ++ y) = wo j0 x + wo j0 y := by
  unfold wo; simp [List.filter_append]

theorem woLen (j0 : I 20) (c : Wire 20) : wo j0 c + hits c j0 = c.length := filterLenAdd c j0

def cpTag (h : M 20) (j0 : I 20) (r c : Wire 20) : Nat :=
  if r.length = 1 then min 2 ((Panel.mk r c).pay (colHit h j0))
  else if hits c j0 = 0 then 0
  else if err h r c = 0 then 1 else 0

def cnTag (h : M 20) (j0 : I 20) (r c : Wire 20) : Nat :=
  if r.length = 1 then min 1 ((Panel.mk r c).pay (byCol h j0))
  else if hits c j0 = 0 then 0
  else if err h r c = 0 then 0 else 1

def costWith (pf : Nat → Nat → Nat → Nat → Nat) (h : M 20) (j0 : I 20) (t : Panel 20) : Nat :=
  pf (wo j0 t.c) t.r.length (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)

def billA (h : M 20) (j0 : I 20) (s : State 20) : Nat := total s (costWith priceA h j0)
def billB (h : M 20) (j0 : I 20) (s : State 20) : Nat := total s (costWith priceB h j0)

def FitsCell (h : M 20) (i0 j0 : I 20) (p : Q 20 → Nat) : Prop :=
  (∀ i, i ≠ i0 → p (byRow h i) = 0) ∧
  (∀ j, j ≠ j0 → p (byCol h j) = 0) ∧
  (∀ i j, ¬(i = i0 ∧ j = j0) → p (visit i j) ≤ 1)

theorem fitsCellTransfer {h : M 20} {i0 j0 : I 20} {s z : State 20}
    (hf : FitsCell h i0 j0 (tally s)) (he : ∀ q, Stable q → tally s q = tally z q) :
    FitsCell h i0 j0 (tally z) :=
  ⟨fun i hi => by rw [← he _ (stableByRow h i)]; exact hf.1 i hi,
   fun j hj => by rw [← he _ (stableByCol h j)]; exact hf.2.1 j hj,
   fun i j hne => by rw [← he _ (stableVisit i j)]; exact hf.2.2 i j hne⟩

theorem fitsCellPart {h : M 20} {i0 j0 : I 20} {s : State 20}
    (hf : FitsCell h i0 j0 (tally s)) {x : Panel 20} (hx : x ∈ s) :
    FitsCell h i0 j0 x.pay := by
  have sub (q : Q 20) : x.pay q ≤ tally s q := term s (fun t => t.pay q) hx
  exact ⟨fun i hi => Nat.eq_zero_of_le_zero (by have := sub (byRow h i); have := hf.1 i hi; omega),
         fun j hj => Nat.eq_zero_of_le_zero (by have := sub (byCol h j); have := hf.2.1 j hj; omega),
         fun i j hne => Nat.le_trans (sub _) (hf.2.2 i j hne)⟩

theorem errEqColMiss {h : M 20} {i0 j0 : I 20} {r c : Wire 20}
    (hf : FitsCell h i0 j0 (Panel.mk r c).pay) :
    err h r c = (Panel.mk r c).pay (byCol h j0) := by
  have sum : total (U 20) (fun j => (Panel.mk r c).pay (byCol h j)) = err h r c := by
    simpa [tally, Panel.pay, err] using tallyColSplit h [⟨r, c⟩]
  rw [← sum]
  have e : (fun j => (Panel.mk r c).pay (byCol h j)) =
      fun j => (Panel.mk r c).pay (byCol h j0) * (if j0 = j then 1 else 0) := by
    funext j; by_cases hj : j = j0
    · subst hj; simp
    · have hj' : j0 ≠ j := fun h' => hj h'.symm
      simp [hj', hf.2.1 j hj]
  rw [e, scale, oneIndex, Nat.mul_one]

theorem errLe1Ge2 {h : M 20} {i0 j0 : I 20} {r c : Wire 20}
    (hf : FitsCell h i0 j0 (Panel.mk r c).pay)
    (hwo : 1 ≤ wo j0 c) (hk : 2 ≤ r.length) :
    hits c j0 ≤ 1 ∧ err h r c ≤ hits c j0 ∧ Simple r ∧ Simple c := by
  have exOtherCol : ∃ y ∈ c, y.1 ≠ j0 := by
    have hp : 0 < (c.filter (fun y => y.1 != j0)).length := hwo
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hp
    have hmem := List.mem_filter.mp hy
    exact ⟨y, hmem.1, by simpa using hmem.2⟩
  obtain ⟨y0, hy0, hy0ne⟩ := exOtherCol
  have hcj0_le1 : hits c j0 ≤ 1 := by
    by_cases hri0 : ∀ a ∈ r, a.1 = i0
    · have hr0 : hits r i0 = r.length := by
        have hf0 := filterLenAdd r i0
        have he : r.filter (fun a => a.1 != i0) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha; simp [hri0 a ha]
        rw [he, List.length_nil] at hf0; omega
      have v := hf.2.2 i0 y0.1 (by intro h'; exact hy0ne h'.2)
      rw [visits, hr0] at v
      dsimp only at v
      have hy1 : 1 ≤ hits c y0.1 := positive hy0
      have hm1 : 2 * 1 ≤ r.length * hits c y0.1 := Nat.mul_le_mul hk hy1
      omega
    · have exOtherRow : ∃ a ∈ r, a.1 ≠ i0 := by
        apply Classical.byContradiction
        intro hno; apply hri0; intro a ha
        apply Classical.byContradiction; intro hne; exact hno ⟨a, ha, hne⟩
      obtain ⟨a0, ha0, ha0ne⟩ := exOtherRow
      have v := hf.2.2 a0.1 j0 (by intro h'; exact ha0ne h'.1)
      rw [visits] at v
      dsimp only at v
      have ha1 : 1 ≤ hits r a0.1 := positive ha0
      have hm1 : 1 * hits c j0 ≤ hits r a0.1 * hits c j0 := Nat.mul_le_mul_right _ ha1
      omega
  have sr : Simple r := fun i => by
    have v := hf.2.2 i y0.1 (by intro h'; exact hy0ne h'.2)
    rw [visits] at v
    dsimp only at v
    have hy1 : 1 ≤ hits c y0.1 := positive hy0
    have hm1 : hits r i * 1 ≤ hits r i * hits c y0.1 := Nat.mul_le_mul_left _ hy1
    omega
  have exOtherRow : ∃ a ∈ r, a.1 ≠ i0 := by
    match r, hk with
    | a :: b :: _, _ =>
      have ab := (simpleTail sr).2 b (by simp)
      by_cases ha : a.1 = i0
      · exact ⟨b, by simp, fun hb => ab (ha.trans hb.symm)⟩
      · exact ⟨a, by simp, ha⟩
  obtain ⟨a0, ha0, ha0ne⟩ := exOtherRow
  have sc : Simple c := fun j => by
    have v := hf.2.2 a0.1 j (by intro h'; exact ha0ne h'.1)
    rw [visits] at v
    dsimp only at v
    have ha1 : 1 ≤ hits r a0.1 := positive ha0
    have hm1 : 1 * hits c j ≤ hits r a0.1 * hits c j := Nat.mul_le_mul_right _ ha1
    omega
  have errLe : err h r c ≤ hits c j0 := by
    rw [errEqColMiss hf]
    have e : (Panel.mk r c).pay (byCol h j0) =
        total r (fun x => total c (byCol h j0 x)) := rfl
    rw [e]
    have sumR : total (U 20) (fun i => (Panel.mk r c).pay (byRow h i)) = err h r c := by
      simpa [tally, Panel.pay, err] using tallyRowSplit h [⟨r, c⟩]
    have er0 : err h r c = (Panel.mk r c).pay (byRow h i0) := by
      rw [← sumR]
      have f : (fun i => (Panel.mk r c).pay (byRow h i)) =
          fun i => (Panel.mk r c).pay (byRow h i0) * (if i0 = i then 1 else 0) := by
        funext i; by_cases hi : i = i0
        · subst hi; simp
        · have hi' : i0 ≠ i := fun h' => hi h'.symm
          simp [hi', hf.1 i hi]
      rw [f, scale, oneIndex, Nat.mul_one]
    have ecm : (Panel.mk r c).pay (byRow h i0) = (Panel.mk r c).pay (cellMiss h i0 j0) := by
      have s := tallyRowCellSplit h [⟨r, c⟩] i0
      have s' : total (U 20) (fun j => (Panel.mk r c).pay (cellMiss h i0 j)) = (Panel.mk r c).pay (byRow h i0) := by
        simpa [tally] using s
      rw [← s']
      have f : (fun j => (Panel.mk r c).pay (cellMiss h i0 j)) =
          fun j => (Panel.mk r c).pay (cellMiss h i0 j0) * (if j0 = j then 1 else 0) := by
        funext j; by_cases hj : j = j0
        · subst hj; simp
        · have hj' : j0 ≠ j := fun h' => hj h'.symm
          have h0 : (Panel.mk r c).pay (cellMiss h i0 j) ≤ (Panel.mk r c).pay (byCol h j) := by
            unfold Panel.pay; apply mono; intro x; apply mono; intro y
            unfold cellMiss byCol pin; split
            · simp only [Nat.one_mul]; split <;> omega
            · simp only [Nat.zero_mul]; omega
          have hj0' := hf.2.1 j hj
          have hz0 : (Panel.mk r c).pay (cellMiss h i0 j) = 0 := Nat.eq_zero_of_le_zero (by omega)
          simp [hj', hz0]
      rw [f, scale, oneIndex, Nat.mul_one]
    have v := visitSplit h ⟨r, c⟩ i0 j0
    have hle : (Panel.mk r c).pay (cellMiss h i0 j0) ≤ (Panel.mk r c).pay (visit i0 j0) := by omega
    rw [visits] at hle
    have hri0 : hits r i0 ≤ 1 := sr i0
    have hmul : hits r i0 * hits c j0 ≤ 1 * hits c j0 := Nat.mul_le_mul_right _ hri0
    dsimp only at hle
    rw [← e, ← errEqColMiss hf, er0, ecm]
    omega
  exact ⟨hcj0_le1, errLe, sr, sc⟩

theorem panelLegalCell {h : M 20} {i0 j0 : I 20} (hh : Had 20 10 h)
    (t : Panel 20) (fit : FitsCell h i0 j0 t.pay)
    (pk : 1 ≤ t.r.length) (hwo_le : wo j0 t.c ≤ 19)
    (h12 : 1 ≤ t.c.length → t.r.length ≤ 12) :
    legal (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).1
          t.r.length
          (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).2.1
          (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).2.2 = true := by
  rcases t with ⟨r, c⟩
  by_cases hw0 : wo j0 c = 0
  · simp [normChild, hw0, legal]
  by_cases hleaf : wo j0 c = 1 ∧ cpTag h j0 r c = 0 ∧ cnTag h j0 r c = 0
  · simp [normChild, hleaf.1, hleaf.2.1, hleaf.2.2, legal]
  have hnc : normChild (wo j0 c) (cpTag h j0 r c) (cnTag h j0 r c) =
      (wo j0 c, cpTag h j0 r c, cnTag h j0 r c) := by
    unfold normChild; simp only [hw0, hleaf, ↓reduceIte]
  rw [hnc]
  simp only [legal, decide_eq_true_eq]
  right
  have cp_le : cpTag h j0 r c ≤ 2 := by unfold cpTag; split; omega; split; omega; split <;> omega
  have cn_le : cnTag h j0 r c ≤ 1 := by unfold cnTag; split; omega; split; omega; split <;> omega
  dsimp only at pk hwo_le h12
  refine ⟨by omega, hwo_le, hleaf, cp_le, cn_le, ?_⟩
  by_cases hk1 : r.length = 1
  · exact Or.inl hk1
  · right
    have hk2 : 2 ≤ r.length := by omega
    obtain ⟨hcj0, herr, sr, sc⟩ := errLe1Ge2 fit (by omega) hk2
    have hclen : wo j0 c + hits c j0 = c.length := woLen j0 c
    have hsum : cpTag h j0 r c + cnTag h j0 r c = hits c j0 := by
      unfold cpTag cnTag
      simp only [hk1, ↓reduceIte]
      split
      · omega
      · split <;> omega
    have hcn_eq : cnTag h j0 r c = err h r c := by
      unfold cnTag
      simp only [hk1, ↓reduceIte]
      split
      · rename_i hz; omega
      · split <;> omega
    have hw_eq : wo j0 c + cpTag h j0 r c + cnTag h j0 r c = c.length := by omega
    have hw2 : 2 ≤ c.length := by
      apply Classical.byContradiction
      intro hlt
      have hc1 : c.length = 1 := by omega
      have hwo1 : wo j0 c = 1 := by omega
      have hz0 : hits c j0 = 0 := by omega
      have hcp0 : cpTag h j0 r c = 0 := by unfold cpTag; simp only [hk1, hz0, ↓reduceIte]
      have hcn0 : cnTag h j0 r c = 0 := by unfold cnTag; simp only [hk1, hz0, ↓reduceIte]
      exact hleaf ⟨hwo1, hcp0, hcn0⟩
    have c1 := damagedCap20 hh sr sc hw2
    have c2 := damagedCap20 (h := tr h) ⟨hh.2, hh.1⟩ sc sr hk2
    rw [err_tr] at c2
    have hk12 : r.length ≤ 12 := h12 (by omega)
    exact ⟨hk2, hk12, by omega, by rw [hw_eq, hcn_eq]; exact c1, by rw [hw_eq, hcn_eq]; exact c2⟩

theorem woBound {h : M 20} {i0 j0 : I 20} {t : Panel 20}
    (fit : FitsCell h i0 j0 t.pay) (hr : 0 < t.r.length) : wo j0 t.c ≤ 19 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hr
  have hp := positive hx
  have sc_other : ∀ j, j ≠ j0 → hits t.c j ≤ 1 := fun j hj => by
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (show 0 < t.r.length from hr)
    by_cases hxi : x.1 = i0
    · have v := fit.2.2 x.1 j (by intro h'; exact hj h'.2)
      rw [visits] at v
      have : 1 * hits t.c j ≤ hits t.r x.1 * hits t.c j := Nat.mul_le_mul_right _ hp
      omega
    · have v := fit.2.2 x.1 j (by intro h'; exact hxi h'.1)
      rw [visits] at v
      have : 1 * hits t.c j ≤ hits t.r x.1 * hits t.c j := Nat.mul_le_mul_right _ hp
      omega
  have e : ∀ j, hits (t.c.filter (fun y => y.1 != j0)) j ≤ if j = j0 then 0 else 1 := fun j => by
    by_cases hj : j = j0
    · subst hj; simp [hitsFilterSelf]
    · simp only [hj, ↓reduceIte]; rw [hitsFilterEq t.c j0 j hj]; exact sc_other j hj
  have u := mono (U 20) e
  rw [mass] at u
  have sumEq : total (U 20) (fun j => if j = j0 then 0 else 1) +
      total (U 20) (fun j => if j0 = j then 1 else 0) = total (U 20) (fun _ => 1) := by
    rw [← plus]; apply congrArg (total (U 20)); funext j
    by_cases hj : j = j0
    · subst hj; simp
    · have hj' : j0 ≠ j := fun h' => hj h'.symm; simp [hj, hj']
  rw [oneIndex, totalConst, lengthU] at sumEq
  unfold wo; omega

theorem costWith_norm (pf : Nat → Nat → Nat → Nat → Nat)
    (hnorm : ∀ a k b c, pf (normChild a b c).1 k (normChild a b c).2.1 (normChild a b c).2.2 = pf a k b c)
    (h : M 20) (j0 : I 20) (t : Panel 20) :
    pf (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).1 t.r.length
       (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).2.1
       (normChild (wo j0 t.c) (cpTag h j0 t.r t.c) (cnTag h j0 t.r t.c)).2.2 =
    costWith pf h j0 t := hnorm _ _ _ _

theorem tagChange {h : M 20} {j0 : I 20} {x y : Panel 20}
    (hr : 0 < x.r.length) (width : x.c.length = y.c.length) (uses : x.r.length = y.r.length)
    (paths : ∀ q, Stable q → x.pay q = y.pay q) :
    wo j0 x.c = wo j0 y.c ∧
    cpTag h j0 x.r x.c = cpTag h j0 y.r y.c ∧
    cnTag h j0 x.r x.c = cnTag h j0 y.r y.c := by
  have e1 := colSplit h x j0
  have e2 := colSplit h y j0
  have heq : x.r.length * hits x.c j0 = x.r.length * hits y.c j0 := by
    rw [← e1, paths (colHit h j0) (stableColHit h j0),
        paths (byCol h j0) (stableByCol h j0), e2, ← uses]
  have hc : hits x.c j0 = hits y.c j0 := Nat.eq_of_mul_eq_mul_left hr heq
  have hwo : wo j0 x.c = wo j0 y.c := by have := woLen j0 x.c; have := woLen j0 y.c; omega
  have herr : err h x.r x.c = err h y.r y.c := paths (miss h) (stableMiss h)
  refine ⟨hwo, ?_, ?_⟩
  · unfold cpTag; rw [uses, hc, herr, paths (colHit h j0) (stableColHit h j0)]
  · unfold cnTag; rw [uses, hc, herr, paths (byCol h j0) (stableByCol h j0)]

theorem cellSplitOK {forbid : Bool} {unit : Nat} {pf : Nat → Nat → Nat → Nat → Nat}
    {h : M 20} {i0 j0 : I 20} (hh : Had 20 10 h)
    (htable : ∀ w, w ≤ 19 → testWo forbid unit pf w = true)
    (hnorm : ∀ a k b c, pf (normChild a b c).1 k (normChild a b c).2.1 (normChild a b c).2.2 = pf a k b c)
    {r x y : Wire 20} (hr : 0 < r.length) (hx : 0 < x.length) (hy : 0 < y.length)
    (hwo_nz : wo j0 (x ++ y) ≠ 0)
    (fit : FitsCell h i0 j0 (Panel.mk r (x ++ y)).pay)
    (hnoPure : forbid = true → (wo j0 x = 0 → x.length = 1) ∧ (wo j0 y = 0 → y.length = 1)) :
    costWith pf h j0 ⟨r, x ++ y⟩ ≤ unit + costWith pf h j0 ⟨r, x⟩ + costWith pf h j0 ⟨r, y⟩ := by
  have fitA : FitsCell h i0 j0 (Panel.mk r x).pay :=
    ⟨fun i hi => by have := payC r x y (byRow h i); have := fit.1 i hi; omega,
     fun j hj => by have := payC r x y (byCol h j); have := fit.2.1 j hj; omega,
     fun i j hne => by have := payC r x y (visit i j); have := fit.2.2 i j hne; omega⟩
  have fitB : FitsCell h i0 j0 (Panel.mk r y).pay :=
    ⟨fun i hi => by have := payC r x y (byRow h i); have := fit.1 i hi; omega,
     fun j hj => by have := payC r x y (byCol h j); have := fit.2.1 j hj; omega,
     fun i j hne => by have := payC r x y (visit i j); have := fit.2.2 i j hne; omega⟩
  have hw_le := woBound fit hr
  have h12 : r.length ≤ 12 := by
    by_cases hk1 : r.length = 1
    · omega
    · obtain ⟨hcj0, herr, sr, sc⟩ := errLe1Ge2 fit (by omega) (by omega)
      have hclen := woLen j0 (x ++ y)
      have hc2 : 2 ≤ (x ++ y).length := by rw [List.length_append]; omega
      have dc := damagedCap20 hh sr sc hc2
      have := cap20Limit (x ++ y).length
      omega
  dsimp only at hw_le
  have hlP := panelLegalCell hh ⟨r, x ++ y⟩ fit hr hw_le (fun _ => h12)
  have hl1 := panelLegalCell hh ⟨r, x⟩ fitA hr (by have := woApp j0 x y; dsimp only; omega) (fun _ => h12)
  have hl2 := panelLegalCell hh ⟨r, y⟩ fitB hr (by have := woApp j0 x y; dsimp only; omega) (fun _ => h12)
  have hwo_eq := woApp j0 x y
  have hne1 : 1 ≤ wo j0 x + cpTag h j0 r x + cnTag h j0 r x := by
    by_cases hwx : wo j0 x = 0
    · have hcx : hits x j0 = x.length := by have := woLen j0 x; omega
      have hcx_pos : 1 ≤ hits x j0 := by omega
      unfold cpTag cnTag
      by_cases hk1 : r.length = 1
      · simp only [hk1, ↓reduceIte]
        have sp := colSplit h ⟨r, x⟩ j0; dsimp only at sp; rw [hk1, Nat.one_mul] at sp; omega
      · simp only [hk1, show hits x j0 ≠ 0 by omega, ↓reduceIte]; split <;> omega
    · omega
  have hne2 : 1 ≤ wo j0 y + cpTag h j0 r y + cnTag h j0 r y := by
    by_cases hwy : wo j0 y = 0
    · have hcy : hits y j0 = y.length := by have := woLen j0 y; omega
      have hcy_pos : 1 ≤ hits y j0 := by omega
      unfold cpTag cnTag
      by_cases hk1 : r.length = 1
      · simp only [hk1, ↓reduceIte]
        have sp := colSplit h ⟨r, y⟩ j0; dsimp only at sp; rw [hk1, Nat.one_mul] at sp; omega
      · simp only [hk1, show hits y j0 ≠ 0 by omega, ↓reduceIte]; split <;> omega
    · omega
  have hcp_ok : cpOK r.length (cpTag h j0 r (x ++ y)) (cpTag h j0 r x) (cpTag h j0 r y) = true := by
    by_cases hk1 : r.length = 1
    · simp only [cpOK, cpTag, hk1, ↓reduceIte]
      have hpC : (Panel.mk r (x ++ y)).pay (colHit h j0) =
          (Panel.mk r x).pay (colHit h j0) + (Panel.mk r y).pay (colHit h j0) := payC r x y (colHit h j0)
      rw [hpC]
      generalize ha : (Panel.mk r x).pay (colHit h j0) = a
      generalize hb : (Panel.mk r y).pay (colHit h j0) = b
      have : min 2 a = 0 ∨ min 2 a = 1 ∨ min 2 a = 2 := by omega
      have : min 2 b = 0 ∨ min 2 b = 1 ∨ min 2 b = 2 := by omega
      rcases ‹min 2 a = 0 ∨ min 2 a = 1 ∨ min 2 a = 2› with h1 | h1 | h1 <;>
      rcases ‹min 2 b = 0 ∨ min 2 b = 1 ∨ min 2 b = 2› with h2 | h2 | h2 <;>
      rw [h1, h2, show min 2 (a + b) = min 2 (min 2 a + min 2 b) by omega, h1, h2] <;> decide
    · simp only [cpOK, cpTag, hk1, ↓reduceIte]
      obtain ⟨hcj0, herr, _, _⟩ := errLe1Ge2 fit (by omega) (by omega)
      have hh_eq : hits (x ++ y) j0 = hits x j0 + hits y j0 := app x y _
      have he_eq : err h r (x ++ y) = err h r x + err h r y := by
        simpa [Panel.pay, err] using payC r x y (miss h)
      by_cases hx0 : hits x j0 = 0
      · by_cases hy0 : hits y j0 = 0
        · simp [hh_eq, hx0, hy0]
        · have he0 : err h r x = 0 := by
            rw [errEqColMiss fitA]
            have sp := colSplit h ⟨r, x⟩ j0; rw [hx0, Nat.mul_zero] at sp; omega
          simp [hh_eq, hx0, hy0, he_eq, he0]
      · have hy0 : hits y j0 = 0 := by omega
        have he0 : err h r y = 0 := by
          rw [errEqColMiss fitB]
          have sp := colSplit h ⟨r, y⟩ j0; rw [hy0, Nat.mul_zero] at sp; omega
        simp [hh_eq, hx0, hy0, he_eq, he0]
  have hcn_ok : cnOK r.length (cnTag h j0 r (x ++ y)) (cnTag h j0 r x) (cnTag h j0 r y) = true := by
    by_cases hk1 : r.length = 1
    · simp only [cnOK, cnTag, hk1, ↓reduceIte, payC]
      generalize ha : (Panel.mk r x).pay (byCol h j0) = a
      generalize hb : (Panel.mk r y).pay (byCol h j0) = b
      have : min 1 a = 0 ∨ min 1 a = 1 := by omega
      have : min 1 b = 0 ∨ min 1 b = 1 := by omega
      rcases ‹min 1 a = 0 ∨ min 1 a = 1› with h1 | h1 <;>
      rcases ‹min 1 b = 0 ∨ min 1 b = 1› with h2 | h2 <;>
      rw [h1, h2, show min 1 (a + b) = min 1 (min 1 a + min 1 b) by omega, h1, h2] <;> decide
    · simp only [cnOK, cnTag, hk1, ↓reduceIte]
      obtain ⟨hcj0, herr, _, _⟩ := errLe1Ge2 fit (by omega) (by omega)
      have hh_eq : hits (x ++ y) j0 = hits x j0 + hits y j0 := app x y _
      have he_eq : err h r (x ++ y) = err h r x + err h r y := by
        simpa [Panel.pay, err] using payC r x y (miss h)
      by_cases hx0 : hits x j0 = 0
      · by_cases hy0 : hits y j0 = 0
        · simp [hh_eq, hx0, hy0]
        · have he0 : err h r x = 0 := by
            rw [errEqColMiss fitA]
            have sp := colSplit h ⟨r, x⟩ j0; rw [hx0, Nat.mul_zero] at sp; omega
          simp [hh_eq, hx0, hy0, he_eq, he0]
      · have hy0 : hits y j0 = 0 := by omega
        have he0 : err h r y = 0 := by
          rw [errEqColMiss fitB]
          have sp := colSplit h ⟨r, y⟩ j0; rw [hy0, Nat.mul_zero] at sp; omega
        simp [hh_eq, hx0, hy0, he_eq, he0]
  have hpure_sym : ∀ (u v : Wire 20), u ++ v = x ++ y ∨ u ++ v = y ++ x →
      (forbid = true → wo j0 u = 0 → u.length = 1) →
      pureChildOK forbid (wo j0 u) (cpTag h j0 r (x ++ y)) (cnTag h j0 r (x ++ y))
        (cpTag h j0 r u) (cnTag h j0 r u) (cpTag h j0 r v) (cnTag h j0 r v) = true := by
    intro u v heq hpu
    cases forbid with
    | false => simp [pureChildOK]
    | true =>
      by_cases hwu : wo j0 u = 0
      · have hu1 := hpu rfl hwu
        have hhu : hits u j0 = 1 := by have := woLen j0 u; omega
        have hsum_cp : (Panel.mk r (x ++ y)).pay (colHit h j0) =
            (Panel.mk r u).pay (colHit h j0) + (Panel.mk r v).pay (colHit h j0) := by
          rcases heq with h1 | h1
          · rw [← h1]; exact payC r u v (colHit h j0)
          · have e1 := payC r x y (colHit h j0)
            have e2 := payC r y x (colHit h j0)
            have e3 := payC r u v (colHit h j0)
            have e4 : (Panel.mk r (u ++ v)).pay (colHit h j0) = (Panel.mk r (y ++ x)).pay (colHit h j0) := by rw [h1]
            omega
        have hsum_cn : (Panel.mk r (x ++ y)).pay (byCol h j0) =
            (Panel.mk r u).pay (byCol h j0) + (Panel.mk r v).pay (byCol h j0) := by
          rcases heq with h1 | h1
          · rw [← h1]; exact payC r u v (byCol h j0)
          · have e1 := payC r x y (byCol h j0)
            have e2 := payC r y x (byCol h j0)
            have e3 := payC r u v (byCol h j0)
            have : (Panel.mk r (u ++ v)).pay (byCol h j0) = (Panel.mk r (y ++ x)).pay (byCol h j0) := by rw [h1]
            omega
        have hsum_u := colSplit h ⟨r, u⟩ j0
        rw [hhu, Nat.mul_one] at hsum_u
        by_cases hk1 : r.length = 1
        · rw [hk1] at hsum_u
          simp only [pureChildOK, cpTag, cnTag, hk1, ↓reduceIte, hwu]
          have : (Panel.mk r u).pay (colHit h j0) = 1 ∧ (Panel.mk r u).pay (byCol h j0) = 0 ∨
                 (Panel.mk r u).pay (colHit h j0) = 0 ∧ (Panel.mk r u).pay (byCol h j0) = 1 := by omega
          rcases this with ⟨hc1, hn0⟩ | ⟨hc0, hn1⟩
          · rw [hc1, hn0, hsum_cn, hn0]; simp
          · rw [hc0, hn1, hsum_cp, hc0]; simp
        · simp only [pureChildOK, cpTag, cnTag, hk1, ↓reduceIte, hwu]
          have hsum_err : err h r (x ++ y) = err h r u + err h r v := by
            rcases heq with h1 | h1
            · rw [← h1]; exact payC r u v (miss h)
            · have e1 := payC r x y (miss h); have e2 := payC r y x (miss h); have e3 := payC r u v (miss h)
              have e4 : (Panel.mk r (u ++ v)).pay (miss h) = (Panel.mk r (y ++ x)).pay (miss h) := by rw [h1]
              change (Panel.mk r (x ++ y)).pay (miss h) = (Panel.mk r u).pay (miss h) + (Panel.mk r v).pay (miss h)
              omega
          have hhu_nz : hits u j0 ≠ 0 := by omega
          have : err h r u = 0 ∨ err h r u ≠ 0 := by omega
          have hparent_h : hits (x ++ y) j0 ≠ 0 := by
            have h1' : hits (x ++ y) j0 = hits x j0 + hits y j0 := app x y _
            have h2' : hits (y ++ x) j0 = hits y j0 + hits x j0 := app y x _
            have h3' : hits (u ++ v) j0 = hits u j0 + hits v j0 := app u v _
            rcases heq with h1 | h1
            · rw [h1] at h3'; omega
            · rw [h1] at h3'; omega
          obtain ⟨hcj0, _, _, _⟩ := errLe1Ge2 fit (by omega) (by omega)
          have hhv0 : hits v j0 = 0 := by
            have h1' : hits (x ++ y) j0 = hits x j0 + hits y j0 := app x y _
            have h2' : hits (y ++ x) j0 = hits y j0 + hits x j0 := app y x _
            have h3' : hits (u ++ v) j0 = hits u j0 + hits v j0 := app u v _
            rcases heq with h1 | h1
            · rw [h1] at h3'; omega
            · rw [h1] at h3'; omega
          have herrv0 : err h r v = 0 := by
            have fitV : FitsCell h i0 j0 (Panel.mk r v).pay := by
              rcases heq with h1 | h1
              · rw [← h1] at fit; exact ⟨fun i hi => by have := payC r u v (byRow h i); have := fit.1 i hi; omega,
                  fun j hj => by have := payC r u v (byCol h j); have := fit.2.1 j hj; omega,
                  fun i j hne => by have := payC r u v (visit i j); have := fit.2.2 i j hne; omega⟩
              · have fit_yx : FitsCell h i0 j0 (Panel.mk r (y ++ x)).pay :=
                  ⟨fun i hi => by have := payC r x y (byRow h i); have := payC r y x (byRow h i); have := fit.1 i hi; omega,
                   fun j hj => by have := payC r x y (byCol h j); have := payC r y x (byCol h j); have := fit.2.1 j hj; omega,
                   fun i j hne => by have := payC r x y (visit i j); have := payC r y x (visit i j); have := fit.2.2 i j hne; omega⟩
                rw [← h1] at fit_yx; exact ⟨fun i hi => by have := payC r u v (byRow h i); have := fit_yx.1 i hi; omega,
                  fun j hj => by have := payC r u v (byCol h j); have := fit_yx.2.1 j hj; omega,
                  fun i j hne => by have := payC r u v (visit i j); have := fit_yx.2.2 i j hne; omega⟩
            rw [errEqColMiss fitV]; have sp := colSplit h ⟨r, v⟩ j0; rw [hhv0, Nat.mul_zero] at sp; omega
          simp only [hhu_nz, hhv0, hparent_h, ↓reduceIte, hsum_err, herrv0, Nat.add_zero]
          split <;> simp
      · simp [pureChildOK, hwu]
  have hlP_raw : legal (wo j0 x + wo j0 y) r.length (cpTag h j0 r (x ++ y)) (cnTag h j0 r (x ++ y)) = true := by
    by_cases hleaf : wo j0 (x ++ y) = 1 ∧ cpTag h j0 r (x ++ y) = 0 ∧ cnTag h j0 r (x ++ y) = 0
    · have hhz : hits (x ++ y) j0 = 0 := by
        unfold cpTag cnTag at hleaf
        by_cases hk1 : r.length = 1
        · simp only [hk1, ↓reduceIte] at hleaf
          have sp := colSplit h ⟨r, x ++ y⟩ j0; dsimp only at sp; rw [hk1, Nat.one_mul] at sp; omega
        · simp only [hk1, ↓reduceIte] at hleaf
          split at hleaf
          · assumption
          · split at hleaf <;> omega
      have := woLen j0 (x ++ y); rw [List.length_append] at this; omega
    · dsimp only at hlP
      simp only [normChild, hwo_nz, ↓reduceIte, hleaf] at hlP
      rw [hwo_eq] at hlP; exact hlP
  have cp_le : cpTag h j0 r x ≤ 2 := by unfold cpTag; split; omega; split; omega; split <;> omega
  have cp_le2 : cpTag h j0 r y ≤ 2 := by unfold cpTag; split; omega; split; omega; split <;> omega
  have cn_le : cnTag h j0 r x ≤ 1 := by unfold cnTag; split; omega; split; omega; split <;> omega
  have cn_le2 : cnTag h j0 r y ≤ 1 := by unfold cnTag; split; omega; split; omega; split <;> omega
  have res := splitStep (htable _ (by omega)) hlP_raw (by omega) hcp_ok hcn_ok hne1 hne2
    cp_le cp_le2 cn_le cn_le2
    (hpure_sym x y (Or.inl rfl) (fun hf => (hnoPure hf).1))
    (hpure_sym y x (Or.inr rfl) (fun hf => (hnoPure hf).2))
    hl1 hl2 (fun a b c => hnorm a r.length b c)
  rw [← hwo_eq] at res
  exact res

theorem cellMergeOK {forbid : Bool} {unit : Nat} {pf : Nat → Nat → Nat → Nat → Nat}
    {h : M 20} {i0 j0 : I 20} (hh : Had 20 10 h)
    (htable : ∀ w, w ≤ 19 → testWo forbid unit pf w = true)
    (_hnorm : ∀ a k b c, pf (normChild a b c).1 k (normChild a b c).2.1 (normChild a b c).2.2 = pf a k b c)
    {r t c : Wire 20} (hr : 0 < r.length) (ht : 0 < t.length) (hc : 0 < c.length)
    (fit : FitsCell h i0 j0 (Panel.mk (r ++ t) c).pay)
    (hzero : ∀ k cp cn, pf 0 k cp cn = 0)
    (hleaf1 : ∀ k, pf 1 k 0 0 = 0) :
    costWith pf h j0 ⟨r, c⟩ + costWith pf h j0 ⟨t, c⟩ ≤ costWith pf h j0 ⟨r ++ t, c⟩ := by
  by_cases hwo0 : wo j0 c = 0
  · simp [costWith, hwo0, hzero]
  have fit1 : FitsCell h i0 j0 (Panel.mk r c).pay :=
    ⟨fun i hi => by have := payR r t c (byRow h i); have := fit.1 i hi; omega,
     fun j hj => by have := payR r t c (byCol h j); have := fit.2.1 j hj; omega,
     fun i j hne => by have := payR r t c (visit i j); have := fit.2.2 i j hne; omega⟩
  have fit2 : FitsCell h i0 j0 (Panel.mk t c).pay :=
    ⟨fun i hi => by have := payR r t c (byRow h i); have := fit.1 i hi; omega,
     fun j hj => by have := payR r t c (byCol h j); have := fit.2.1 j hj; omega,
     fun i j hne => by have := payR r t c (visit i j); have := fit.2.2 i j hne; omega⟩
  have hk2 : 2 ≤ (r ++ t).length := by simp; omega
  obtain ⟨hcj0, herr, sr, sc⟩ := errLe1Ge2 fit (by omega) hk2
  by_cases hz : hits c j0 = 0
  · have tag0 : ∀ (w : Wire 20), cpTag h j0 w c = 0 ∧ cnTag h j0 w c = 0 := fun w => by
      have sp := colSplit h ⟨w, c⟩ j0; rw [hz, Nat.mul_zero] at sp
      exact ⟨by unfold cpTag; split; omega; simp, by unfold cnTag; split; omega; simp⟩
    by_cases hw1 : wo j0 c = 1
    · have e1 := tag0 r; have e2 := tag0 t
      simp [costWith, hw1, e1.1, e1.2, e2.1, e2.2, hleaf1]
    · have hw2 : 2 ≤ wo j0 c := by omega
      have hw_le := woBound fit (by simp; omega)
      have h12 : (r ++ t).length ≤ 12 := by
        have := damagedCap20 hh sr sc (by have := woLen j0 c; omega)
        have := cap20Limit c.length; omega
      have hleafP : ¬(wo j0 c = 1 ∧ cpTag h j0 (r ++ t) c = 0 ∧ cnTag h j0 (r ++ t) c = 0) := by omega
      have hlP := panelLegalCell hh ⟨r ++ t, c⟩ fit (by simp; omega) hw_le (fun _ => h12)
      simp only [normChild, hwo0, ↓reduceIte, hleafP] at hlP
      have hl1 := panelLegalCell hh ⟨r, c⟩ fit1 hr hw_le (fun _ => by dsimp only; rw [List.length_append] at h12; omega)
      have hl2 := panelLegalCell hh ⟨t, c⟩ fit2 ht hw_le (fun _ => by dsimp only; rw [List.length_append] at h12; omega)
      have tr1 := tag0 r; have tr2 := tag0 t; have trP := tag0 (r ++ t)
      have hnf1 : ¬(wo j0 c = 1 ∧ cpTag h j0 r c = 0 ∧ cnTag h j0 r c = 0) := by omega
      have hnf2 : ¬(wo j0 c = 1 ∧ cpTag h j0 t c = 0 ∧ cnTag h j0 t c = 0) := by omega
      simp only [normChild, hwo0, ↓reduceIte, hnf1] at hl1
      simp only [normChild, hwo0, ↓reduceIte, hnf2] at hl2
      rw [List.length_append] at hlP
      have res := mergeStep (htable _ hw_le) hlP hwo0 hr ht (by omega) (by omega)
        (by simp [trP.1, trP.2, tr1.1, tr1.2, tr2.1, tr2.2]) hl1 hl2
      simpa [costWith, List.length_append] using res
  · have hz1 : hits c j0 = 1 := by omega
    have hw_le := woBound fit (by simp; omega)
    have h12 : (r ++ t).length ≤ 12 := by
      have := damagedCap20 hh sr sc (by have := woLen j0 c; omega)
      have := cap20Limit c.length; omega
    have hnf : ∀ (w : Wire 20), ¬(wo j0 c = 1 ∧ cpTag h j0 w c = 0 ∧ cnTag h j0 w c = 0) := by
      intro w hbad
      have sp := colSplit h ⟨w, c⟩ j0; dsimp only at sp; rw [hz1, Nat.mul_one] at sp
      unfold cpTag cnTag at hbad
      by_cases hw1 : w.length = 1
      · simp only [hw1, ↓reduceIte] at hbad; rw [hw1] at sp; omega
      · simp only [hw1, hz1, ↓reduceIte, show (1 = 0) = False by decide] at hbad
        by_cases he : err h w c = 0 <;> simp only [he, ↓reduceIte] at hbad <;> omega
    have hlP := panelLegalCell hh ⟨r ++ t, c⟩ fit (by simp; omega) hw_le (fun _ => h12)
    have hl1 := panelLegalCell hh ⟨r, c⟩ fit1 hr hw_le (fun _ => by dsimp only; rw [List.length_append] at h12; omega)
    have hl2 := panelLegalCell hh ⟨t, c⟩ fit2 ht hw_le (fun _ => by dsimp only; rw [List.length_append] at h12; omega)
    simp only [normChild, hwo0, ↓reduceIte, hnf] at hlP hl1 hl2
    rw [List.length_append] at hlP
    have htag1 : ∀ (w : Wire 20) (fw : FitsCell h i0 j0 (Panel.mk w c).pay), 0 < w.length →
        (cpTag h j0 w c = 1 ∧ cnTag h j0 w c = 0 ∧ err h w c = 0) ∨
        (cpTag h j0 w c = 0 ∧ cnTag h j0 w c = 1 ∧ err h w c = 1) := by
      intro w fw hw
      have sp := colSplit h ⟨w, c⟩ j0; rw [hz1, Nat.mul_one] at sp
      have herr_w := errEqColMiss fw
      by_cases h1 : w.length = 1
      · rw [h1] at sp
        unfold cpTag cnTag; simp only [h1, ↓reduceIte]
        by_cases he : err h w c = 0
        · left; omega
        · right; omega
      · have hw2 : 2 ≤ w.length := by omega
        obtain ⟨_, he_le, _, _⟩ := errLe1Ge2 fw (by omega) hw2
        unfold cpTag cnTag; simp only [h1, show hits c j0 ≠ 0 by omega, ↓reduceIte]
        by_cases he : err h w c = 0
        · left; simp [he]
        · right; simp [he]; omega
    have s1 := htag1 r fit1 hr
    have s2 := htag1 t fit2 ht
    have sP := htag1 (r ++ t) fit (by simp; omega)
    have he_add : err h (r ++ t) c = err h r c + err h t c := by
      simpa [Panel.pay, err] using payR r t c (miss h)
    have hrel : (cpTag h j0 (r ++ t) c == 0 && cnTag h j0 (r ++ t) c == 0 &&
          cpTag h j0 r c == 0 && cnTag h j0 r c == 0 && cpTag h j0 t c == 0 && cnTag h j0 t c == 0) ||
        (cpTag h j0 (r ++ t) c == 1 && cnTag h j0 (r ++ t) c == 0 &&
          cpTag h j0 r c == 1 && cnTag h j0 r c == 0 && cpTag h j0 t c == 1 && cnTag h j0 t c == 0) ||
        (cpTag h j0 (r ++ t) c == 0 && cnTag h j0 (r ++ t) c == 1 &&
          ((cpTag h j0 r c == 1 && cnTag h j0 r c == 0 && cpTag h j0 t c == 0 && cnTag h j0 t c == 1) ||
           (cpTag h j0 r c == 0 && cnTag h j0 r c == 1 && cpTag h j0 t c == 1 && cnTag h j0 t c == 0))) = true := by
      rcases s1 with ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ <;>
      rcases s2 with ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ <;>
      rcases sP with ⟨ap, bp, ep⟩ | ⟨ap, bp, ep⟩ <;>
      first | omega | simp [a1, b1, a2, b2, ap, bp]
    have hp1 : cpTag h j0 r c + cnTag h j0 r c ≤ 1 := by rcases s1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
    have hp2 : cpTag h j0 t c + cnTag h j0 t c ≤ 1 := by rcases s2 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
    have res := mergeStep (htable _ hw_le) hlP hwo0 hr ht hp1 hp2 hrel hl1 hl2
    simpa [costWith, List.length_append] using res

def PosRows (s : State 20) : Prop := ∀ t ∈ s, 0 < t.r.length

theorem accountA0 {h : M 20} {i0 j0 : I 20} {s : State 20} {g : Nat} (hh : Had 20 10 h)
    (run : Run s g) (fit : FitsCell h i0 j0 (tally s)) (pos : PosRows s) :
    billA h j0 s ≤ 24 * g := by
  induction run with
  | done leaf =>
    refine Nat.le_of_eq (zeros (fun t ht => ?_))
    have hc1 := leaf t ht
    have hcl := woLen j0 t.c
    by_cases hw0 : wo j0 t.c = 0
    · simp [costWith, hw0, priceA_zero_wo]
    · have hw1 : wo j0 t.c = 1 := by omega
      have hz0 : hits t.c j0 = 0 := by omega
      have sp := colSplit h t j0; rw [hz0, Nat.mul_zero] at sp
      have hcp0 : cpTag h j0 t.r t.c = 0 := by
        unfold cpTag; split; · simp [show t.pay (colHit h j0) = 0 by omega]
        · simp
      have hcn0 : cnTag h j0 t.r t.c = 0 := by
        unfold cnTag; split; · simp [show t.pay (byCol h j0) = 0 by omega]
        · simp
      simp [costWith, hw1, hcp0, hcn0, priceA_leaf1]
  | reorder same _ ih =>
    rw [show billA h j0 _ = billA h j0 _ from permTotal same (costWith priceA h j0)]
    exact ih (fitsCellTransfer fit (fun q _ => permTotal same (fun t => t.pay q)))
      (fun t ht => pos t (same.symm.subset ht))
  | @change x y s g width uses paths _ ih =>
    have hx := pos x (by simp)
    obtain ⟨hwo, hcp, hcn⟩ := tagChange (h := h) (j0 := j0) hx width uses paths
    specialize ih (fitsCellTransfer fit (fun q hq => by simp only [tally, cons, paths q hq]))
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact pos t (by simp [ht]))
    simp only [billA, cons, costWith] at ih ⊢
    rw [hwo, uses, hcp, hcn]; exact ih
  | @share r t c s g a b d' _ ih =>
    have after : FitsCell h i0 j0 (tally (⟨r ++ t, c⟩ :: s)) := fitsCellTransfer fit (fun q _ => by
      simp only [tally, cons, payR, Nat.add_assoc])
    have posA : PosRows (⟨r ++ t, c⟩ :: s) := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · simp; omega
      · exact pos u (by simp [hu])
    have pay := cellMergeOK hh (fun _ h' => woOK_A h') priceA_norm a b d'
      (fitsCellPart after (by simp)) priceA_zero_wo priceA_leaf1
    specialize ih after posA
    simp only [billA, cons] at ih ⊢; omega
  | @gate r x y s g a b d' _ ih =>
    have after : FitsCell h i0 j0 (tally (⟨r, x⟩ :: ⟨r, y⟩ :: s)) := fitsCellTransfer fit (fun q _ => by
      simp only [tally, cons, payC, Nat.add_assoc])
    have posA : PosRows (⟨r, x⟩ :: ⟨r, y⟩ :: s) := fun u hu => by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact a
      · exact a
      · exact pos u (by simp [hu])
    have pay : costWith priceA h j0 ⟨r, x ++ y⟩ ≤ 24 + costWith priceA h j0 ⟨r, x⟩ + costWith priceA h j0 ⟨r, y⟩ := by
      by_cases hwo0 : wo j0 (x ++ y) = 0
      · simp [costWith, hwo0, priceA_zero_wo]
      · exact cellSplitOK hh (fun _ h' => woOK_A h') priceA_norm a b d' hwo0
          (fitsCellPart fit (by simp)) (by simp)
    specialize ih after posA
    simp only [billA, cons] at ih ⊢; omega
  | extra _ ih => specialize ih fit pos; omega

theorem accountEither {h : M 20} {i0 j0 : I 20} {s : State 20} {g : Nat} (hh : Had 20 10 h)
    (run : Run s g) (fit : FitsCell h i0 j0 (tally s)) (pos : PosRows s) :
    billA h j0 s + 24 ≤ 24 * g ∨
    (billB h j0 s ≤ 12 * g ∧ ∀ t ∈ s, wo j0 t.c = 0 → t.c.length = 1) := by
  induction run with
  | done leaf =>
    right
    refine ⟨Nat.le_of_eq (zeros (fun t ht => ?_)), fun t ht _ => leaf t ht⟩
    have hc1 := leaf t ht
    have hcl := woLen j0 t.c
    by_cases hw0 : wo j0 t.c = 0
    · simp [costWith, hw0, priceB_zero_wo]
    · have hw1 : wo j0 t.c = 1 := by omega
      have hz0 : hits t.c j0 = 0 := by omega
      have sp := colSplit h t j0; rw [hz0, Nat.mul_zero] at sp
      have hcp0 : cpTag h j0 t.r t.c = 0 := by
        unfold cpTag; split; · simp [show t.pay (colHit h j0) = 0 by omega]
        · simp
      have hcn0 : cnTag h j0 t.r t.c = 0 := by
        unfold cnTag; split; · simp [show t.pay (byCol h j0) = 0 by omega]
        · simp
      simp [costWith, hw1, hcp0, hcn0, priceB_leaf1]
  | reorder same _ ih =>
    rcases ih (fitsCellTransfer fit (fun q _ => permTotal same (fun t => t.pay q)))
      (fun t ht => pos t (same.symm.subset ht)) with hA | ⟨hB, hP⟩
    · left; rw [show billA h j0 _ = billA h j0 _ from permTotal same (costWith priceA h j0)]; exact hA
    · right; exact ⟨by rw [show billB h j0 _ = billB h j0 _ from permTotal same (costWith priceB h j0)]; exact hB,
        fun t ht hw => hP t (same.subset ht) hw⟩
  | @change x y s g width uses paths _ ih =>
    have hx := pos x (by simp)
    obtain ⟨hwo, hcp, hcn⟩ := tagChange (h := h) (j0 := j0) hx width uses paths
    rcases ih (fitsCellTransfer fit (fun q hq => by simp only [tally, cons, paths q hq]))
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact pos t (by simp [ht])) with hA | ⟨hB, hP⟩
    · left; simp only [billA, cons, costWith] at hA ⊢; rw [hwo, uses, hcp, hcn]; exact hA
    · right; refine ⟨by simp only [billB, cons, costWith] at hB ⊢; rw [hwo, uses, hcp, hcn]; exact hB, ?_⟩
      intro t ht hw
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [width]; exact hP y (by simp) (by rw [← hwo]; exact hw)
      · exact hP t (by simp [ht]) hw
  | @share r t c s g a b d' _ ih =>
    have after : FitsCell h i0 j0 (tally (⟨r ++ t, c⟩ :: s)) := fitsCellTransfer fit (fun q _ => by
      simp only [tally, cons, payR, Nat.add_assoc])
    have posA : PosRows (⟨r ++ t, c⟩ :: s) := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · simp; omega
      · exact pos u (by simp [hu])
    rcases ih after posA with hA | ⟨hB, hP⟩
    · left
      have pay := cellMergeOK hh (fun _ h' => woOK_A h') priceA_norm a b d'
        (fitsCellPart after (by simp)) priceA_zero_wo priceA_leaf1
      simp only [billA, cons] at hA ⊢; omega
    · right
      have pay := cellMergeOK hh (fun _ h' => woOK_B h') priceB_norm a b d'
        (fitsCellPart after (by simp)) priceB_zero_wo priceB_leaf1
      refine ⟨by simp only [billB, cons] at hB ⊢; omega, ?_⟩
      intro u hu hw
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact hP ⟨r ++ t, c⟩ (by simp) hw
      · exact hP ⟨r ++ t, c⟩ (by simp) hw
      · exact hP u (by simp [hu]) hw
  | @gate r x y s g a b d' next ih =>
    have after : FitsCell h i0 j0 (tally (⟨r, x⟩ :: ⟨r, y⟩ :: s)) := fitsCellTransfer fit (fun q _ => by
      simp only [tally, cons, payC, Nat.add_assoc])
    have posA : PosRows (⟨r, x⟩ :: ⟨r, y⟩ :: s) := fun u hu => by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact a
      · exact a
      · exact pos u (by simp [hu])
    by_cases hwo0 : wo j0 (x ++ y) = 0
    · left
      have hA0 := accountA0 hh next after posA
      have hwx : wo j0 x = 0 := by have := woApp j0 x y; omega
      have hwy : wo j0 y = 0 := by have := woApp j0 x y; omega
      simp only [billA, cons, costWith, hwo0, hwx, hwy, priceA_zero_wo] at hA0 ⊢
      omega
    · rcases ih after posA with hA | ⟨hB, hP⟩
      · left
        have pay := cellSplitOK hh (fun _ h' => woOK_A h') priceA_norm a b d' hwo0
          (fitsCellPart fit (by simp)) (by simp)
        simp only [billA, cons] at hA ⊢; omega
      · right
        have pay := cellSplitOK hh (fun _ h' => woOK_B h') priceB_norm a b d' hwo0
          (fitsCellPart fit (by simp)) (fun _ => ⟨hP ⟨r, x⟩ (by simp), hP ⟨r, y⟩ (by simp)⟩)
        refine ⟨by simp only [billB, cons] at hB ⊢; omega, ?_⟩
        intro u hu hw
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd hw hwo0
        · exact hP u (by simp [hu]) hw
  | extra _ ih =>
    rcases ih fit pos with hA | ⟨hB, hP⟩
    · left; omega
    · right; exact ⟨by omega, hP⟩

def SingleCell (h : M 20) (i0 j0 : I 20) (s : State 20) : Prop :=
  (∀ i, i ≠ i0 → tally s (byRow h i) = 0) ∧
  (∀ j, j ≠ j0 → tally s (byCol h j) = 0) ∧
  1 ≤ tally s (miss h)

theorem singleCell101_run {h : M 20} {i0 j0 : I 20} {s : State 20} {g : Nat}
    (hh : Had 20 10 h) (tgt : Target h s) (sc : SingleCell h i0 j0 s) (run : Run s g) :
    101 ≤ g := by
  have fit : FitsCell h i0 j0 (tally s) := by
    refine ⟨sc.1, sc.2.1, fun i j hne => ?_⟩
    have sp := targetCellSplit tgt i j
    have hcm0 : tally s (cellMiss h i j) = 0 := by
      by_cases hi : i = i0
      · have hj : j ≠ j0 := fun h' => hne ⟨hi, h'⟩
        have le := term (U 20) (fun r => tally s (cellMiss h r j)) (List.mem_finRange i)
        rw [tallyColCellSplit h s j] at le; have := sc.2.1 j hj; omega
      · have le := term (U 20) (fun c => tally s (cellMiss h i c)) (List.mem_finRange j)
        rw [tallyRowCellSplit h s i] at le; have := sc.1 i hi; omega
    omega
  have pos : PosRows s := fun t ht => by obtain ⟨a, ha, _⟩ := tgt.2.1 t ht; simp [ha]
  have rowInfo : ∀ t ∈ s,
      (wo j0 t.c = 19 ∧ t.r.length = 1 ∧ cpTag h j0 t.r t.c = 1 ∧ cnTag h j0 t.r t.c = 0) ∨
      (wo j0 t.c = 19 ∧ t.r.length = 1 ∧ cpTag h j0 t.r t.c = 2 ∧ cnTag h j0 t.r t.c = 1) := by
    intro t ht
    obtain ⟨a, ha, hex⟩ := tgt.2.1 t ht
    have ht_fit := fitsCellPart fit ht
    have hmiss_eq := errEqColMiss ht_fit
    have hwo_eq : wo j0 t.c = 19 := by
      have hc_other : ∀ j, j ≠ j0 → hits t.c j = 1 := fun j hj => by
        have h0 : total t.c (byCol h j a) = 0 := by
          have := ht_fit.2.1 j hj
          have : t.pay (byCol h j) = total t.c (byCol h j a) := by unfold Panel.pay; rw [ha]; simp
          omega
        have := hex j; omega
      have e : hits (t.c.filter (fun y => y.1 != j0)) =
          fun j => if j = j0 then 0 else 1 := by
        funext j; by_cases hj : j = j0
        · subst hj; simp [hitsFilterSelf]
        · simp [hj, hitsFilterEq t.c j0 j hj, hc_other j hj]
      have u := mass (t.c.filter (fun y => y.1 != j0))
      rw [e] at u
      have sumEq : total (U 20) (fun j => if j = j0 then 0 else 1) +
          total (U 20) (fun j => if j0 = j then 1 else 0) = total (U 20) (fun _ => 1) := by
        rw [← plus]; apply congrArg (total (U 20)); funext j
        by_cases hj : j = j0
        · subst hj; simp
        · have hj' : j0 ≠ j := fun h' => hj h'.symm; simp [hj, hj']
      rw [oneIndex, totalConst, lengthU] at sumEq
      unfold wo; omega
    have hcol_split := colSplit h t j0
    have hlen_c := woLen j0 t.c
    have hcm_eq : total t.c (byCol h j0 a) = t.pay (byCol h j0) := by unfold Panel.pay; rw [ha]; simp
    have hhex := hex j0
    rw [ha, List.length_singleton, Nat.one_mul] at hcol_split
    rw [hcm_eq] at hhex
    have hlen1 : t.r.length = 1 := by simp [ha]
    by_cases he : t.pay (byCol h j0) = 0
    · left; refine ⟨hwo_eq, hlen1, ?_, ?_⟩
      · unfold cpTag; simp only [hlen1, ↓reduceIte]; change min 2 (t.pay (colHit h j0)) = 1; omega
      · unfold cnTag; simp only [hlen1, ↓reduceIte]; change min 1 (t.pay (byCol h j0)) = 0; omega
    · right; refine ⟨hwo_eq, hlen1, ?_, ?_⟩
      · unfold cpTag; simp only [hlen1, ↓reduceIte]; change min 2 (t.pay (colHit h j0)) = 2; omega
      · unfold cnTag; simp only [hlen1, ↓reduceIte]; change min 1 (t.pay (byCol h j0)) = 1; omega
  have hasDirty : ∃ t ∈ s, 1 ≤ t.pay (miss h) := by
    apply Classical.byContradiction
    intro hno
    have h0 : tally s (miss h) = 0 := zeros (fun t ht => by
      apply Classical.byContradiction; intro hne; exact hno ⟨t, ht, by omega⟩)
    have := sc.2.2; omega
  have cleanB : ∀ t ∈ s, costWith priceA h j0 t = 120 := fun t ht => by
    rcases rowInfo t ht with ⟨w, k, p, n⟩ | ⟨w, k, p, n⟩ <;>
    simp [costWith, w, k, p, n, rootA_clean, rootA_dirty]
  have billA_eq : billA h j0 s = 2400 := by
    have : billA h j0 s = 120 * s.length := by
      unfold billA
      have e : total s (costWith priceA h j0) = total s (fun _ => 120) := by
        clear hasDirty rowInfo fit pos sc tgt run
        induction s with
        | nil => rfl
        | cons t s ih => simp only [cons, cleanB t (by simp), ih (fun u hu => cleanB u (by simp [hu]))]
      rw [e, totalConst, Nat.mul_comm]
    rw [this, tgt.1]
  have billB_ge : 1203 ≤ billB h j0 s := by
    obtain ⟨td, htd, hdirty⟩ := hasDirty
    obtain ⟨pre, post, hs⟩ := List.mem_iff_append.mp htd
    have tdB : costWith priceB h j0 td = 63 := by
      rcases rowInfo td htd with ⟨w, k, p, n⟩ | ⟨w, k, p, n⟩
      · have h0 := errEqColMiss (fitsCellPart fit htd)
        have hbz : td.pay (byCol h j0) = 0 := by
          unfold cnTag at n; simp only [k, ↓reduceIte] at n; change min 1 (td.pay (byCol h j0)) = 0 at n; omega
        change err h td.r td.c = td.pay (byCol h j0) at h0
        change 1 ≤ err h td.r td.c at hdirty; omega
      · simp [costWith, w, k, p, n, rootB_dirty]
    have restB : ∀ l : List (Panel 20), (∀ t ∈ l, t ∈ s) → 60 * l.length ≤ total l (costWith priceB h j0) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t l ih =>
        have h1 : 60 ≤ costWith priceB h j0 t := by
          rcases rowInfo t (hl t (by simp)) with ⟨w, k, p, n⟩ | ⟨w, k, p, n⟩ <;>
          simp [costWith, w, k, p, n, rootB_clean, rootB_dirty]
        have h2 := ih (fun u hu => hl u (by simp [hu]))
        simp only [List.length_cons, cons]; omega
    have hpre := restB pre (fun t ht => by rw [hs]; simp [ht])
    have hpost := restB post (fun t ht => by rw [hs]; simp [ht])
    have hlen : pre.length + 1 + post.length = 20 := by
      have := tgt.1; rw [hs, List.length_append, List.length_cons] at this; omega
    unfold billB
    rw [hs, app, cons, tdB]
    omega
  rcases accountEither hh run fit pos with hA | ⟨hB, _⟩ <;> omega

theorem singleCell101 {v : List (Wire 20)} {g : Nat} {h : M 20} {i0 j0 : I 20} {s : State 20}
    (hh : Had 20 10 h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (sc : SingleCell h i0 j0 s) : 101 ≤ g :=
  singleCell101_run hh (integerToTarget matrix) sc (reverseProgram program outputs)

end H20SingleCell
