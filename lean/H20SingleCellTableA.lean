import H20Capacity
import H20SingleCellPrices

set_option autoImplicit false
namespace H20SingleCell

open S07

def cpOK (k cp p1 p2 : Nat) : Bool :=
  if k = 1 then
    match cp with
    | 0 => p1 == 0 && p2 == 0
    | 1 => (p1 == 1 && p2 == 0) || (p1 == 0 && p2 == 1)
    | 2 => (p1 == 2 && p2 == 0) || (p1 == 0 && p2 == 2) || (p1 == 1 && p2 == 1) ||
           (p1 == 2 && p2 == 1) || (p1 == 1 && p2 == 2) || (p1 == 2 && p2 == 2)
    | _ => false
  else
    p1 + p2 == cp

def cnOK (k cn n1 n2 : Nat) : Bool :=
  if k = 1 then
    match cn with
    | 0 => n1 == 0 && n2 == 0
    | 1 => (n1 == 1 && n2 == 0) || (n1 == 0 && n2 == 1) || (n1 == 1 && n2 == 1)
    | _ => false
  else
    n1 + n2 == cn

def pureChildOK (forbid : Bool) (wo1 cp cn p1 n1 p2 n2 : Nat) : Bool :=
  !forbid || !(wo1 == 0) || ((p1 == 1 && n1 == 0 && n2 == cn) || (p1 == 0 && n1 == 1 && p2 == cp))

def legal (wo k cp cn : Nat) : Bool :=
  decide ((wo = 0 ∧ cp = 0 ∧ cn = 0) ∨
    (1 ≤ wo ∧ wo ≤ 19 ∧ ¬(wo = 1 ∧ cp = 0 ∧ cn = 0) ∧ cp ≤ 2 ∧ cn ≤ 1 ∧
      (k = 1 ∨ (2 ≤ k ∧ k ≤ 12 ∧ cp + cn ≤ 1 ∧
        k ≤ cap20 (wo + cp + cn) + cn ∧ wo + cp + cn ≤ cap20 k + cn))))

def legalB (wo k cp cn : Nat) : Bool :=
  (wo == 0 && cp == 0 && cn == 0) ||
  (Nat.ble 1 wo && Nat.ble wo 19 && !(wo == 1 && cp == 0 && cn == 0) && Nat.ble cp 2 && Nat.ble cn 1 &&
   (k == 1 || (Nat.ble 2 k && Nat.ble k 12 && Nat.ble (cp + cn) 1 &&
     Nat.ble k (cap20 (wo + cp + cn) + cn) && Nat.ble (wo + cp + cn) (cap20 k + cn))))

theorem legal_eq_legalB (wo k cp cn : Nat) : legal wo k cp cn = legalB wo k cp cn := by
  apply Bool.eq_iff_iff.mpr
  simp only [legal, legalB, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, Nat.ble_eq]
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · right
      have hne : (wo == 1 && cp == 0 && cn == 0) = false := by
        cases hb : (wo == 1 && cp == 0 && cn == 0) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact absurd ⟨hb.1.1, hb.1.2, hb.2⟩ h3
      refine ⟨⟨⟨⟨⟨h1, h2⟩, hne⟩, h4⟩, h5⟩, ?_⟩
      rcases h6 with h6 | ⟨h7, h8, h9, h10, h11⟩
      · exact Or.inl h6
      · exact Or.inr ⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, h11⟩
  · intro h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · right
      have hnot : ¬(wo = 1 ∧ cp = 0 ∧ cn = 0) := by
        rintro ⟨rfl, rfl, rfl⟩; simp at h3
      refine ⟨h1, h2, hnot, h4, h5, ?_⟩
      rcases h6 with h6 | ⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, h11⟩
      · exact Or.inl h6
      · exact Or.inr ⟨h7, h8, h9, h10, h11⟩

def normChild (wo cp cn : Nat) : Nat × Nat × Nat :=
  if wo = 0 then (0, 0, 0) else if wo = 1 ∧ cp = 0 ∧ cn = 0 then (0, 0, 0) else (wo, cp, cn)

theorem normChild_fst (wo cp cn : Nat) :
    (normChild wo cp cn).1 = (if wo == 0 || (wo == 1 && cp == 0 && cn == 0) then 0 else wo) := by
  unfold normChild
  by_cases h0 : wo = 0
  · simp [h0]
  · by_cases h1 : wo = 1 ∧ cp = 0 ∧ cn = 0
    · simp [h1]
    · simp only [h0, h1, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      symm
      apply ite_eq_right
      rintro (h | ⟨⟨rfl, rfl⟩, rfl⟩)
      · exact h
      · exact h1 ⟨rfl, rfl, rfl⟩

theorem normChild_snd1 (wo cp cn : Nat) :
    (normChild wo cp cn).2.1 = (if (normChild wo cp cn).1 == 0 then 0 else cp) := by
  unfold normChild
  by_cases h0 : wo = 0 <;> by_cases h1 : wo = 1 ∧ cp = 0 ∧ cn = 0 <;> simp [h0, h1]

theorem normChild_snd2 (wo cp cn : Nat) :
    (normChild wo cp cn).2.2 = (if (normChild wo cp cn).1 == 0 then 0 else cn) := by
  unfold normChild
  by_cases h0 : wo = 0 <;> by_cases h1 : wo = 1 ∧ cp = 0 ∧ cn = 0 <;> simp [h0, h1]

def cpPairs (k cp : Nat) : List (Nat × Nat) :=
  if k == 1 then
    match cp with
    | 0 => [(0, 0)]
    | 1 => [(1, 0), (0, 1)]
    | 2 => [(2, 0), (0, 2), (1, 1), (2, 1), (1, 2), (2, 2)]
    | _ => []
  else
    match cp with
    | 0 => [(0, 0)]
    | 1 => [(1, 0), (0, 1)]
    | 2 => [(2, 0), (1, 1), (0, 2)]
    | _ => []

def cnPairs (k cn : Nat) : List (Nat × Nat) :=
  if k == 1 then
    match cn with
    | 0 => [(0, 0)]
    | 1 => [(1, 0), (0, 1), (1, 1)]
    | _ => []
  else
    match cn with
    | 0 => [(0, 0)]
    | 1 => [(1, 0), (0, 1)]
    | _ => []

def each (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

def testSplit (forbid : Bool) (unit : Nat) (priceFn : Nat → Nat → Nat → Nat → Nat)
    (wo k cp cn : Nat) : Bool :=
  let p := priceFn wo k cp cn
  let ps := cpPairs k cp
  let ns := cnPairs k cn
  each (wo + 1) fun wo1 =>
    let wo2 := wo - wo1
    ps.all fun pp =>
      ns.all fun np =>
        let a1 := if wo1 == 0 || (wo1 == 1 && pp.1 == 0 && np.1 == 0) then 0 else wo1
        let b1 := if a1 == 0 then 0 else pp.1
        let c1 := if a1 == 0 then 0 else np.1
        let a2 := if wo2 == 0 || (wo2 == 1 && pp.2 == 0 && np.2 == 0) then 0 else wo2
        let b2 := if a2 == 0 then 0 else pp.2
        let c2 := if a2 == 0 then 0 else np.2
        !(Nat.ble 1 (wo1 + pp.1 + np.1) && Nat.ble 1 (wo2 + pp.2 + np.2) &&
          pureChildOK forbid wo1 cp cn pp.1 np.1 pp.2 np.2 &&
          pureChildOK forbid wo2 cp cn pp.2 np.2 pp.1 np.1 &&
          legalB a1 k b1 c1 && legalB a2 k b2 c2) ||
        Nat.ble p (unit + priceFn a1 k b1 c1 + priceFn a2 k b2 c2)

def mergeOpts (cp cn : Nat) : List (Nat × Nat × Nat × Nat) :=
  match cp, cn with
  | 0, 0 => [(0, 0, 0, 0)]
  | 1, 0 => [(1, 0, 1, 0)]
  | 0, 1 => [(1, 0, 0, 1), (0, 1, 1, 0)]
  | _, _ => []

def testMerge (priceFn : Nat → Nat → Nat → Nat → Nat) (wo k cp cn : Nat) : Bool :=
  let p := priceFn wo k cp cn
  Nat.ble k 1 || (List.range k).all fun k1 =>
    let k2 := k - k1
    Nat.blt k1 1 || Nat.blt k2 1 || (mergeOpts cp cn).all fun o =>
      !(legalB wo k1 o.1 o.2.1 && legalB wo k2 o.2.2.1 o.2.2.2) ||
      Nat.ble (priceFn wo k1 o.1 o.2.1 + priceFn wo k2 o.2.2.1 o.2.2.2) p

def testState (forbid : Bool) (unit : Nat) (priceFn : Nat → Nat → Nat → Nat → Nat)
    (wo k cp cn : Nat) : Bool :=
  (wo == 0) || !legalB wo k cp cn || (testSplit forbid unit priceFn wo k cp cn && testMerge priceFn wo k cp cn)

def testK (forbid : Bool) (unit : Nat) (priceFn : Nat → Nat → Nat → Nat → Nat) (wo k : Nat) : Bool :=
  each 3 fun cp => each 2 fun cn => testState forbid unit priceFn wo k cp cn

def testWo (forbid : Bool) (unit : Nat) (priceFn : Nat → Nat → Nat → Nat → Nat) (wo : Nat) : Bool :=
  each 13 fun k => testK forbid unit priceFn wo k

theorem each_get {n : Nat} {p : Nat → Bool} (h : each n p = true) {i : Nat} (hi : i < n) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem tableA_0 : each 5 (testWo false 24 priceA) = true := by decide +kernel
theorem tableA_5 : testWo false 24 priceA 5 = true := by decide +kernel
theorem tableA_6 : testWo false 24 priceA 6 = true := by decide +kernel
theorem tableA_7 : testWo false 24 priceA 7 = true := by decide +kernel
theorem tableA_8 : testWo false 24 priceA 8 = true := by decide +kernel
theorem tableA_9 : testWo false 24 priceA 9 = true := by decide +kernel
theorem tableA_10 : testWo false 24 priceA 10 = true := by decide +kernel
theorem tableA_11 : testWo false 24 priceA 11 = true := by decide +kernel
theorem tableA_12 : testWo false 24 priceA 12 = true := by decide +kernel
theorem tableA_13 : testWo false 24 priceA 13 = true := by decide +kernel
theorem tableA_14 : testWo false 24 priceA 14 = true := by decide +kernel
theorem tableA_15 : testWo false 24 priceA 15 = true := by decide +kernel
theorem tableA_16 : testWo false 24 priceA 16 = true := by decide +kernel
theorem tableA_17 : testWo false 24 priceA 17 = true := by decide +kernel
theorem tableA_18 : testWo false 24 priceA 18 = true := by decide +kernel
theorem tableA_19 : testWo false 24 priceA 19 = true := by decide +kernel

theorem rootA_clean : priceA 19 1 1 0 = 120 := by decide +kernel
theorem rootA_dirty : priceA 19 1 2 1 = 120 := by decide +kernel

theorem woOK_A {wo : Nat} (h : wo ≤ 19) : testWo false 24 priceA wo = true := by
  by_cases h0 : wo < 5
  · exact each_get tableA_0 h0
  match wo, h, h0 with
  | 5, _, _ => exact tableA_5
  | 6, _, _ => exact tableA_6
  | 7, _, _ => exact tableA_7
  | 8, _, _ => exact tableA_8
  | 9, _, _ => exact tableA_9
  | 10, _, _ => exact tableA_10
  | 11, _, _ => exact tableA_11
  | 12, _, _ => exact tableA_12
  | 13, _, _ => exact tableA_13
  | 14, _, _ => exact tableA_14
  | 15, _, _ => exact tableA_15
  | 16, _, _ => exact tableA_16
  | 17, _, _ => exact tableA_17
  | 18, _, _ => exact tableA_18
  | 19, _, _ => exact tableA_19
  | n + 20, h, _ => omega

theorem priceA_zero_wo (k cp cn : Nat) : priceA 0 k cp cn = 0 := rfl
theorem priceA_leaf1 (k : Nat) : priceA 1 k 0 0 = 0 := by
  unfold priceA; change (0 >>> (8 * (k - 1))) &&& 255 = 0; rw [Nat.zero_shiftRight, Nat.zero_and]

theorem priceA_norm (wo k cp cn : Nat) :
    priceA (normChild wo cp cn).1 k (normChild wo cp cn).2.1 (normChild wo cp cn).2.2 =
    priceA wo k cp cn := by
  unfold normChild
  split
  · rename_i h0; subst h0; rfl
  · split
    · rename_i h1 h2; rw [h2.1, h2.2.1, h2.2.2, priceA_leaf1, priceA_zero_wo]
    · rfl

theorem splitStep {forbid : Bool} {unit : Nat} {pf : Nat → Nat → Nat → Nat → Nat}
    {wo1 wo2 k cp cn p1 p2 n1 n2 : Nat}
    (ht : testWo forbid unit pf (wo1 + wo2) = true)
    (hp : legal (wo1 + wo2) k cp cn = true)
    (hwo : wo1 + wo2 ≠ 0)
    (hcp : cpOK k cp p1 p2 = true) (hcn : cnOK k cn n1 n2 = true)
    (hne1 : 1 ≤ wo1 + p1 + n1) (hne2 : 1 ≤ wo2 + p2 + n2)
    (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 2) (hn1 : n1 ≤ 1) (hn2 : n2 ≤ 1)
    (hpu1 : pureChildOK forbid wo1 cp cn p1 n1 p2 n2 = true)
    (hpu2 : pureChildOK forbid wo2 cp cn p2 n2 p1 n1 = true)
    (hl1 : legal (normChild wo1 p1 n1).1 k (normChild wo1 p1 n1).2.1 (normChild wo1 p1 n1).2.2 = true)
    (hl2 : legal (normChild wo2 p2 n2).1 k (normChild wo2 p2 n2).2.1 (normChild wo2 p2 n2).2.2 = true)
    (hnorm : ∀ a b c, pf (normChild a b c).1 k (normChild a b c).2.1 (normChild a b c).2.2 = pf a k b c) :
    pf (wo1 + wo2) k cp cn ≤ unit + pf wo1 k p1 n1 + pf wo2 k p2 n2 := by
  have hlt := hp; simp only [legal, decide_eq_true_eq] at hlt
  have hk : k ≤ 12 := by
    rcases hlt with ⟨h, _, _⟩ | ⟨_, _, _, _, _, h⟩
    · omega
    · rcases h with rfl | ⟨_, h2, _⟩
      · omega
      · exact h2
  have hcp_le : cp ≤ 2 := by
    rcases hlt with ⟨_, h, _⟩ | ⟨_, _, _, h, _, _⟩
    · omega
    · exact h
  have hcn_le : cn ≤ 1 := by
    rcases hlt with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩
    · omega
    · exact h
  have hs := each_get (each_get (each_get ht (i := k) (by omega)) (i := cp) (by omega)) (i := cn) (by omega)
  have hpB : legalB (wo1 + wo2) k cp cn = true := by rw [← legal_eq_legalB]; exact hp
  have hw0 : (wo1 + wo2 == 0) = false := beq_eq_false_iff_ne.mpr hwo
  simp only [testState, hw0, hpB, Bool.false_or, Bool.not_true, Bool.and_eq_true] at hs
  have hsp1 := each_get hs.1 (i := wo1) (by omega)
  have he : wo1 + wo2 - wo1 = wo2 := by omega
  rw [he] at hsp1
  have hpp_mem : (p1, p2) ∈ cpPairs k cp := by
    unfold cpPairs; by_cases hk1 : k = 1
    · simp only [hk1, beq_self_eq_true, ↓reduceIte] at hcp ⊢
      match cp, hcp with
      | 0, h => simp [cpOK] at h; simp [h]
      | 1, h => simp [cpOK] at h; simp [h]
      | 2, h =>
        simp [cpOK] at h
        rcases h with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
    · simp only [show (k == 1) = false by simp [hk1], Bool.false_eq_true, ↓reduceIte] at hcp ⊢
      have : p1 + p2 = cp := by simpa [cpOK, hk1] using hcp
      match cp, this with
      | 0, h => simp; omega
      | 1, h => simp; omega
      | 2, h => simp; omega
  have hnp_mem : (n1, n2) ∈ cnPairs k cn := by
    unfold cnPairs; by_cases hk1 : k = 1
    · simp only [hk1, beq_self_eq_true, ↓reduceIte] at hcn ⊢
      match cn, hcn with
      | 0, h => simp [cnOK] at h; simp [h]
      | 1, h =>
        simp [cnOK] at h
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
    · simp only [show (k == 1) = false by simp [hk1], Bool.false_eq_true, ↓reduceIte] at hcn ⊢
      have : n1 + n2 = cn := by simpa [cnOK, hk1] using hcn
      match cn, this with
      | 0, h => simp; omega
      | 1, h => simp; omega
  have hsp := List.all_eq_true.mp (List.all_eq_true.mp hsp1 (p1, p2) hpp_mem) (n1, n2) hnp_mem
  dsimp only at hsp
  rw [← normChild_fst wo1 p1 n1, ← normChild_snd1 wo1 p1 n1, ← normChild_snd2 wo1 p1 n1,
      ← normChild_fst wo2 p2 n2, ← normChild_snd1 wo2 p2 n2, ← normChild_snd2 wo2 p2 n2,
      ← legal_eq_legalB, ← legal_eq_legalB] at hsp
  have hok : (Nat.ble 1 (wo1 + p1 + n1) && Nat.ble 1 (wo2 + p2 + n2) &&
      pureChildOK forbid wo1 cp cn p1 n1 p2 n2 &&
      pureChildOK forbid wo2 cp cn p2 n2 p1 n1 &&
      legal (normChild wo1 p1 n1).1 k (normChild wo1 p1 n1).2.1 (normChild wo1 p1 n1).2.2 &&
      legal (normChild wo2 p2 n2).1 k (normChild wo2 p2 n2).2.1 (normChild wo2 p2 n2).2.2) = true := by
    simp [Nat.ble_eq, hne1, hne2, hpu1, hpu2, hl1, hl2]
  simp only [hok, Bool.not_true, Bool.false_or, Nat.ble_eq] at hsp
  rw [hnorm, hnorm] at hsp
  exact hsp

theorem mergeStep {forbid : Bool} {unit : Nat} {pf : Nat → Nat → Nat → Nat → Nat}
    {wo k1 k2 cp cn p1 p2 n1 n2 : Nat}
    (ht : testWo forbid unit pf wo = true)
    (hp : legal wo (k1 + k2) cp cn = true)
    (hwo : wo ≠ 0) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hp1 : p1 + n1 ≤ 1) (hp2 : p2 + n2 ≤ 1)
    (hrel : (cp == 0 && cn == 0 && p1 == 0 && n1 == 0 && p2 == 0 && n2 == 0) ||
            (cp == 1 && cn == 0 && p1 == 1 && n1 == 0 && p2 == 1 && n2 == 0) ||
            (cp == 0 && cn == 1 && ((p1 == 1 && n1 == 0 && p2 == 0 && n2 == 1) ||
                                     (p1 == 0 && n1 == 1 && p2 == 1 && n2 == 0))) = true)
    (hl1 : legal wo k1 p1 n1 = true) (hl2 : legal wo k2 p2 n2 = true) :
    pf wo k1 p1 n1 + pf wo k2 p2 n2 ≤ pf wo (k1 + k2) cp cn := by
  have hlt := hp; simp only [legal, decide_eq_true_eq] at hlt
  have hk : k1 + k2 ≤ 12 := by
    rcases hlt with ⟨h, _, _⟩ | ⟨_, _, _, _, _, h⟩
    · omega
    · rcases h with h1 | ⟨_, h2, _⟩
      · omega
      · exact h2
  have hcp_le : cp ≤ 2 := by
    rcases hlt with ⟨_, h, _⟩ | ⟨_, _, _, h, _, _⟩
    · omega
    · exact h
  have hcn_le : cn ≤ 1 := by
    rcases hlt with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩
    · omega
    · exact h
  have hs := each_get (each_get (each_get ht (i := k1 + k2) (by omega)) (i := cp) (by omega)) (i := cn) (by omega)
  have hpB : legalB wo (k1 + k2) cp cn = true := by rw [← legal_eq_legalB]; exact hp
  have hw0 : (wo == 0) = false := beq_eq_false_iff_ne.mpr hwo
  simp only [testState, hw0, hpB, Bool.false_or, Bool.not_true, Bool.and_eq_true] at hs
  have hm := hs.2
  unfold testMerge at hm
  have hbleF : (k1 + k2).ble 1 = false := Bool.eq_false_iff.mpr (by intro h'; rw [Nat.ble_eq] at h'; omega)
  dsimp only at hm
  simp only [hbleF, Bool.false_or] at hm
  have h1_all := List.all_eq_true.mp hm k1 (List.mem_range.mpr (by omega))
  have he : k1 + k2 - k1 = k2 := by omega
  rw [he] at h1_all
  have hblt1 : k1.blt 1 = false := Bool.eq_false_iff.mpr (by intro h'; rw [Nat.blt_eq] at h'; omega)
  have hblt2 : k2.blt 1 = false := Bool.eq_false_iff.mpr (by intro h'; rw [Nat.blt_eq] at h'; omega)
  simp only [hblt1, hblt2, Bool.false_or] at h1_all
  have ho_mem : (p1, n1, p2, n2) ∈ mergeOpts cp cn := by
    unfold mergeOpts
    match cp, cn, hrel with
    | 0, 0, h => simp at h; simp [h]
    | 1, 0, h => simp at h; simp [h]
    | 0, 1, h =>
      simp at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ <;> simp
  have h1 := List.all_eq_true.mp h1_all (p1, n1, p2, n2) ho_mem
  have hok : (legalB wo k1 p1 n1 && legalB wo k2 p2 n2) = true := by
    rw [← legal_eq_legalB, ← legal_eq_legalB]; simp [hl1, hl2]
  simp only [hok, Bool.not_true, Bool.false_or, Nat.ble_eq] at h1
  exact h1

end H20SingleCell
