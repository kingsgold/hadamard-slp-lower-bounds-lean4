import Core

set_option autoImplicit false
namespace S07

theorem signComp {n : Nat} (a b : Bool) (x : Wire n) :
    sign a (sign b x) = sign (a ^^ b) x := by
  cases a <;> cases b <;> simp [sign, flipS, List.map_map, Function.comp_def]

theorem signPayL {n : Nat} (b : Bool) (r c : Wire n) {q : Q n} (hq : Stable q) :
    (Panel.mk (sign b r) c).pay q = (Panel.mk r (sign b c)).pay q := by
  cases b with
  | false => rfl
  | true =>
    simp only [Panel.pay, sign, ↓reduceIte, total, List.map_map]
    have eq : ∀ a, (fun z => q (flipS a) z) = fun z => q a (flipS z) := by
      intro a; funext z
      have e := hq a (flipS z)
      simp [flipS] at e
      exact e
    apply congrArg (total r)
    funext a
    simp only [Function.comp_def, eq a]

theorem signPayR {n : Nat} (b : Bool) (r c : Wire n) {q : Q n} (hq : Stable q) :
    (Panel.mk (sign b r) (sign b c)).pay q = (Panel.mk r c).pay q := by
  rw [signPayL b r (sign b c) hq, signComp]
  cases b <;> simp [sign]

abbrev AdjSlot (α : Type) (n : Nat) := α × (Wire n × Bool)

def adjState {α : Type} {n : Nat} (f : α → Wire n) (ps : List (AdjSlot α n)) : State n :=
  ps.map (fun p => Panel.mk (f p.1) (sign p.2.2 p.2.1))

def AdjOk {α : Type} {n : Nat} (vT : List (Wire n)) (ps : List (AdjSlot α n)) : Prop :=
  (ps.map Prod.fst).Nodup ∧ ∀ p ∈ ps, p.2.1 ∈ vT ∧ 0 < p.2.1.length

theorem adjInsert {α : Type} [DecidableEq α] {n : Nat}
    {vT : List (Wire n)} {gT : Nat} (progT : Built vT gT)
    (key : α) (a : Wire n) (s : Bool) (ha : a ∈ vT) (f : α → Wire n)
    (ps : List (AdjSlot α n)) (ok : AdjOk vT ps) :
    ∃ vT' gT' ps',
      Built vT' gT' ∧
      (∀ x ∈ vT, x ∈ vT') ∧
      AdjOk vT' ps' ∧
      gT' + ps'.length ≤ gT + ps.length + 1 ∧
      (∀ q : Q n, Stable q →
        tally (adjState f ps') q = (Panel.mk (f key) (sign s a)).pay q + tally (adjState f ps) q) ∧
      (∀ x ∈ ps'.map Prod.fst, x = key ∨ x ∈ ps.map Prod.fst) ∧
      (∀ x ∈ ps.map Prod.fst, x ∈ ps'.map Prod.fst) := by
  have ha_pos : 0 < a.length := positiveWire progT a ha
  by_cases hit : ∃ p ∈ ps, p.1 = key
  · obtain ⟨⟨k', b, t⟩, hp, he⟩ := hit
    change k' = key at he
    subst k'
    have hb_mem : b ∈ vT := (ok.2 (key, (b, t)) hp).1
    obtain ⟨pre, post, hs⟩ := List.mem_iff_append.mp hp
    subst ps
    let c := sign s a ++ sign t b
    let vT' := c :: vT
    have progT' : Built vT' (gT + 1) := Built.add progT ha hb_mem s t
    let ps' : List (AdjSlot α n) := (key, (c, false)) :: (pre ++ post)
    refine ⟨vT', gT + 1, ps', progT', fun x hx => List.mem_cons_of_mem c hx, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [ps', List.map_cons, List.map_append]
        have nd := ok.1
        simp only [List.map_append, List.map_cons] at nd
        exact (List.perm_middle (l₁ := pre.map Prod.fst) (a := key) (l₂ := post.map Prod.fst)).nodup_iff.mp nd
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨by simp [vT'], positiveWire progT' c (by simp [vT'])⟩
        · have hm : p ∈ pre ++ (key, (b, t)) :: post := by
            simp at hp' ⊢; rcases hp' with hp' | hp' <;> simp [hp']
          exact ⟨List.mem_cons_of_mem c (ok.2 p hm).1, (ok.2 p hm).2⟩
    · simp only [ps', List.length_cons, List.length_append]; omega
    · intro q _
      have hc : sign false c = sign s a ++ sign t b := by simp [sign, c]
      simp only [ps', adjState, List.map_cons, List.map_append, tally, cons, app, hc, payC]
      omega
    · intro x hx
      simp only [ps', List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inr hx))
    · intro x hx
      simp only [ps', List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with hx | rfl | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx)
  · let ps' : List (AdjSlot α n) := (key, (a, s)) :: ps
    refine ⟨vT, gT, ps', progT, fun x hx => hx, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun hm => by
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        exact hit ⟨p, hp, he⟩, ok.1⟩, ?_⟩
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨ha, ha_pos⟩
      · exact ok.2 p hp'
    · simp only [ps', List.length_cons]; omega
    · intro q _
      simp only [ps', adjState, List.map_cons, tally, cons]
    · intro x hx
      simp only [ps', List.map_cons, List.mem_cons] at hx
      exact hx
    · intro x hx
      simp only [ps', List.map_cons, List.mem_cons]
      exact Or.inr hx

theorem foldOutputsMono {n : Nat} (s : State n) (v : List (Wire n))
    {vT : List (Wire n)} {gT : Nat} (progT : Built vT gT)
    (use : Uses s v) (inT : ∀ t ∈ s, t.r ∈ vT) :
    ∃ vT' gT' ps,
      Built vT' gT' ∧
      (∀ x ∈ vT, x ∈ vT') ∧
      AdjOk vT' ps ∧
      gT' + ps.length ≤ gT + s.length ∧
      (∀ p ∈ ps, p.1 ∈ v) ∧
      (∀ q : Q n, Stable q → tally (adjState id ps) q = tally s (fun x y => q y x)) := by
  induction s with
  | nil =>
    exact ⟨vT, gT, [], progT, fun _ h => h, ⟨List.nodup_nil, by simp⟩,
      by simp, by simp, fun _ _ => rfl⟩
  | cons t s ih =>
    obtain ⟨vT1, gT1, ps1, progT1, sub1, ok1, hlen1, hmem1, tEq1⟩ :=
      ih (fun u hu => use u (by simp [hu])) (fun u hu => inT u (by simp [hu]))
    have htr : t.r ∈ vT1 := sub1 t.r (inT t (by simp))
    obtain ⟨vT2, gT2, ps2, progT2, sub2, ok2, hlen2, hEq2, mIn2, _⟩ :=
      adjInsert progT1 t.c t.r false htr id ps1 ok1
    have hlenT : gT2 + ps2.length ≤ gT + (t :: s).length := by
      simp only [List.length_cons]; omega
    refine ⟨vT2, gT2, ps2, progT2, fun x hx => sub2 x (sub1 x hx), ok2, hlenT, ?_, ?_⟩
    · intro p hp
      have hm := mIn2 p.1 (List.mem_map_of_mem hp)
      rcases hm with he | hm
      · exact he ▸ (use t (by simp)).1
      · obtain ⟨p0, hp0, he0⟩ := List.mem_map.mp hm
        exact he0 ▸ hmem1 p0 hp0
    · intro q hq
      rw [hEq2 q hq, tEq1 q hq]
      simp only [id, sign, Bool.false_eq_true, ↓reduceIte, tally, cons, Panel.pay]
      rw [swap]

theorem peelGates {n : Nat} {v : List (Wire n)} {g : Nat} (prog : Built v g) :
    ∀ {vT : List (Wire n)} {gT : Nat} (_progT : Built vT gT)
      {ps : List (AdjSlot (Wire n) n)} (_ok : AdjOk vT ps)
      (_hmem : ∀ p ∈ ps, p.1 ∈ v),
      ∃ vT' gT' ps',
        Built vT' gT' ∧
        AdjOk vT' ps' ∧
        gT' + ps'.length ≤ gT + ps.length + g ∧
        (∀ p ∈ ps', p.1.length = 1) ∧
        (∀ q : Q n, Stable q → tally (adjState id ps') q = tally (adjState id ps) q) := by
  induction prog with
  | inputs unit =>
    intro vT gT progT ps ok hmem
    exact ⟨vT, gT, ps, progT, ok, by omega, fun p hp => unit p.1 (hmem p hp), fun _ _ => rfl⟩
  | @add v g x y old lx ry p q ih =>
    intro vT gT progT ps ok hmem
    let z := sign p x ++ sign q y
    by_cases hit : ∃ w ∈ ps, w.1 = z
    · obtain ⟨⟨z', a, s⟩, hz, he⟩ := hit
      change z' = z at he
      subst z'
      have ha_mem : a ∈ vT := (ok.2 (z, (a, s)) hz).1
      obtain ⟨pre, post, hs⟩ := List.mem_iff_append.mp hz
      subst ps
      let rest := pre ++ post
      have ndBase : (z :: rest.map Prod.fst).Nodup := by
        have nd := ok.1
        simp only [List.map_append, List.map_cons] at nd
        have hmid := (List.perm_middle (l₁ := pre.map Prod.fst) (a := z) (l₂ := post.map Prod.fst)).nodup_iff.mp nd
        simpa [rest, List.map_append] using hmid
      have okRest : AdjOk vT rest := by
        refine ⟨(List.nodup_cons.mp ndBase).2, fun w hw => ok.2 w (by
          simp only [rest, List.mem_append] at hw
          simp only [List.mem_append, List.mem_cons]
          rcases hw with hw | hw
          · exact Or.inl hw
          · exact Or.inr (Or.inr hw))⟩
      have restNotZ : ∀ w ∈ rest, w.1 ≠ z := by
        have h := (List.nodup_cons.mp ndBase).1
        intro w hw heq
        exact h (heq ▸ List.mem_map_of_mem (f := Prod.fst) hw)
      have restInV : ∀ w ∈ rest, w.1 ∈ v := fun w hw => by
        have hm := hmem w (by
          simp only [rest, List.mem_append] at hw
          simp only [List.mem_append, List.mem_cons]
          rcases hw with hw | hw
          · exact Or.inl hw
          · exact Or.inr (Or.inr hw))
        exact (List.mem_cons.mp hm).resolve_left (restNotZ w hw)
      obtain ⟨vT1, gT1, ps1, progT1, sub1, ok1, hlen1, tEq1, mIn1, _⟩ :=
        adjInsert progT x a (s ^^ p) ha_mem id rest okRest
      have ha1 : a ∈ vT1 := sub1 a ha_mem
      obtain ⟨vT2, gT2, ps2, progT2, sub2, ok2, hlen2, tEq2, mIn2, _⟩ :=
        adjInsert progT1 y a (s ^^ q) ha1 id ps1 ok1
      have hlenR : rest.length + 1 = (pre ++ (z, (a, s)) :: post).length := by
        simp [rest]; omega
      have hmem2 : ∀ w ∈ ps2, w.1 ∈ v := by
        intro w hw
        rcases mIn2 w.1 (List.mem_map_of_mem hw) with rfl | hm1
        · exact ry
        · obtain ⟨w1, hw1, he1⟩ := List.mem_map.mp hm1
          rcases mIn1 w.1 (he1 ▸ List.mem_map_of_mem hw1) with rfl | hm0
          · exact lx
          · obtain ⟨w0, hw0, he0⟩ := List.mem_map.mp hm0
            exact he0 ▸ restInV w0 hw0
      obtain ⟨vT3, gT3, ps3, progT3, ok3, hlen3, unit3, tEq3⟩ := ih progT2 ok2 hmem2
      refine ⟨vT3, gT3, ps3, progT3, ok3, by omega, unit3, fun qt hqt => ?_⟩
      rw [tEq3 qt hqt, tEq2 qt hqt, tEq1 qt hqt]
      have splitPay :
          (Panel.mk z (sign s a)).pay qt =
          (Panel.mk y (sign (s ^^ q) a)).pay qt + (Panel.mk x (sign (s ^^ p) a)).pay qt := by
        change (Panel.mk (sign p x ++ sign q y) (sign s a)).pay qt = _
        rw [payR, signPayL p x (sign s a) hqt, signPayL q y (sign s a) hqt,
            signComp p s a, signComp q s a, Bool.xor_comm p s, Bool.xor_comm q s]
        omega
      have sumEq :
          tally (adjState id (pre ++ (z, (a, s)) :: post)) qt =
          (Panel.mk z (sign s a)).pay qt + tally (adjState id rest) qt := by
        simp only [adjState, rest, id, List.map_append, List.map_cons, tally, app, cons]
        rw [Nat.add_left_comm]
      dsimp only [id] at tEq1 tEq2 ⊢
      rw [sumEq, splitPay]
      omega
    · have hmemV : ∀ w ∈ ps, w.1 ∈ v := fun w hw =>
        (List.mem_cons.mp (hmem w hw)).resolve_left (fun he => hit ⟨w, hw, he⟩)
      obtain ⟨vT', gT', ps', progT', ok', hlen', unit', tEq'⟩ := ih progT ok hmemV
      exact ⟨vT', gT', ps', progT', ok', by omega, unit', tEq'⟩

theorem groupByIndexMono {n : Nat}
    {vT : List (Wire n)} {gT : Nat} (progT : Built vT gT)
    {ps : List (AdjSlot (Wire n) n)} (ok : AdjOk vT ps)
    (unit : ∀ p ∈ ps, p.1.length = 1) :
    ∃ vT' gT' gp,
      Built vT' gT' ∧
      (∀ x ∈ vT, x ∈ vT') ∧
      AdjOk vT' gp ∧
      gT' + gp.length ≤ gT + ps.length ∧
      (∀ q : Q n, Stable q →
        tally (adjState (fun j => [(j, false)]) gp) q = tally (adjState id ps) q) := by
  induction ps with
  | nil =>
    exact ⟨vT, gT, [], progT, fun _ h => h, ⟨List.nodup_nil, by simp⟩, by omega, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨w, a, s⟩ := p
    have hw1 : w.length = 1 := unit (w, (a, s)) (by simp)
    have okTail : AdjOk vT ps := ⟨(List.nodup_cons.mp ok.1).2, fun x hx => ok.2 x (by simp [hx])⟩
    obtain ⟨vT1, gT1, gp1, progT1, sub1, ok1, hlen1, tEq1⟩ :=
      ih okTail (fun x hx => unit x (by simp [hx]))
    have ha1 : a ∈ vT1 := sub1 a (ok.2 (w, (a, s)) (by simp)).1
    match w, hw1 with
    | [(j, b)], _ =>
      obtain ⟨vT2, gT2, gp2, progT2, sub2, ok2, hlen2, hEq2, _, _⟩ :=
        adjInsert progT1 j a (s ^^ b) ha1 (fun i => [(i, false)]) gp1 ok1
      refine ⟨vT2, gT2, gp2, progT2, fun x hx => sub2 x (sub1 x hx), ok2, by simp; omega, ?_⟩
      intro q hq
      rw [hEq2 q hq, tEq1 q hq]
      simp only [adjState, id, List.map_cons, tally, cons]
      have mp : (Panel.mk [(j, false)] (sign (s ^^ b) a)).pay q =
          (Panel.mk [(j, b)] (sign s a)).pay q := by
        have e : [(j, b)] = sign b [(j, false)] := by cases b <;> rfl
        rw [e, signPayL b [(j, false)] (sign s a) hq, signComp, Bool.xor_comm]
      rw [mp]

theorem transposeProgram {n : Nat} {v : List (Wire n)} {g : Nat} {h : M n} {s : State n}
    (prog : Built v g) (out : Uses s v) (tgt : Target h s) :
    ∃ sT : State n,
      Target (tr h) sT ∧
      (∀ q : Q n, Stable q → tally sT (fun x y => q y x) = tally s q) ∧
      Run sT g := by
  let v0 : List (Wire n) := s.map Panel.r
  have prog0 : Built v0 0 := Built.inputs (fun w hw => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    obtain ⟨a, ha, _⟩ := tgt.2.1 t ht
    simp [ha])
  have in0 : ∀ t ∈ s, t.r ∈ v0 := fun t ht => List.mem_map_of_mem ht
  obtain ⟨vT1, gT1, ps1, progT1, _, ok1, hlen1, hmem1, tEq1⟩ :=
    foldOutputsMono s v prog0 out in0
  obtain ⟨vT2, gT2, ps2, progT2, ok2, hlen2, unit2, tEq2⟩ :=
    peelGates prog progT1 ok1 hmem1
  obtain ⟨vT3, gT3, gp, progT3, _, ok3, hlen3, tEq3⟩ :=
    groupByIndexMono progT2 ok2 unit2
  let sT : State n := adjState (fun j => [(j, false)]) gp
  have tallyEq : ∀ q : Q n, Stable q → tally sT (fun x y => q y x) = tally s q := by
    intro q hq
    have hqT : Stable (fun x y => q y x) := fun a b => hq b a
    rw [tEq3 (fun x y => q y x) hqT, tEq2 (fun x y => q y x) hqT, tEq1 (fun x y => q y x) hqT]
  have rowHits : ∀ j : I n, total sT (fun t => hits t.r j) = 1 := by
    intro j
    have nd : (gp.map Prod.fst).Nodup := ok3.1
    have memAll : ∀ j0 : I n, j0 ∈ gp.map Prod.fst := by
      intro j0
      apply Classical.byContradiction
      intro hnot
      have zeroT : tally sT (visit j0 j0) = 0 := by
        unfold sT adjState tally
        refine zeros (fun t ht => ?_)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        have hne : p.1 ≠ j0 := fun e => hnot (e ▸ List.mem_map_of_mem hp)
        rw [visits]
        simp [hits, hne]
      have eq1 := tallyEq (visit j0 j0) (stableVisit j0 j0)
      have inv : (fun x y => visit j0 j0 y x) = visit j0 j0 := by
        funext x y; unfold visit; exact Nat.mul_comm _ _
      rw [inv] at eq1
      have pos1 := targetCellSplit tgt j0 j0
      omega
    have eqTot : total sT (fun t => hits t.r j) = total (gp.map Prod.fst) (fun k => if j = k then 1 else 0) := by
      unfold sT adjState total
      simp only [List.map_map]
      apply congrArg List.sum
      apply congrArg (fun f => List.map f gp)
      funext p
      simp only [Function.comp_def, hits, cons, nil, Nat.add_zero]
      by_cases e : p.1 = j
      · subst e; simp
      · have e' : j ≠ p.1 := fun h => e h.symm
        simp [e, e']
    rw [eqTot]
    exact totalNodupMem nd (memAll j)
  have gpLen : gp.length = n := by
    have sum1 : total (U n) (fun j => total sT (fun t => hits t.r j)) = n := by
      have e : (fun j => total sT (fun t => hits t.r j)) = fun _ => 1 := funext rowHits
      rw [e, totalConst, lengthU, Nat.mul_one]
    rw [swap] at sum1
    have each1 : total sT (fun t => total (U n) (hits t.r)) = sT.length := by
      have e : (fun t : Panel n => total (U n) (hits t.r)) = fun t => t.r.length :=
        funext (fun t => mass t.r)
      rw [e]
      unfold sT adjState total
      simp only [List.map_map]
      have eqL : List.map ((fun t : Panel n => t.r.length) ∘ fun p => Panel.mk [(p.1, false)] (sign p.2.2 p.2.1)) gp =
            gp.map (fun _ => 1) := by
        apply congrArg (fun f => List.map f gp)
        funext p; rfl
      rw [eqL]
      have := totalConst gp 1
      unfold total at this
      simp only [List.length_map, Nat.mul_one] at this ⊢
      exact this
    rw [each1] at sum1
    simpa [sT, adjState] using sum1
  have targetT : Target (tr h) sT := by
    refine ⟨by simpa [sT, adjState] using gpLen, ?_, rowHits⟩
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    refine ⟨(p.1, false), rfl, ?_⟩
    intro i
    have h1 := tallyEq (visit i p.1) (stableVisit i p.1)
    have h2 := tallyEq (cellMiss h i p.1) (stableCellMiss h i p.1)
    have h3 := (tallyTr h tallyEq).2.2.2 i p.1
    have eV : tally sT (fun x y => visit i p.1 y x) = tally sT (visit p.1 i) := by
      congr 1; funext x y; unfold visit; exact Nat.mul_comm _ _
    rw [eV] at h1
    have sSplit := targetCellSplit tgt i p.1
    have all0 : ∀ p' ∈ gp, p' ≠ p → hits [(p'.1, false)] p.1 = 0 := by
      intro p' hp' hne
      have nd := ok3.1
      have hp1ne : p'.1 ≠ p.1 := by
        intro heq
        obtain ⟨a, b, hgp⟩ := List.mem_iff_append.mp hp
        rw [hgp] at nd hp'
        simp only [List.map_append, List.map_cons] at nd
        have hmid := (List.perm_middle (l₁ := a.map Prod.fst) (a := p.1) (l₂ := b.map Prod.fst)).nodup_iff.mp nd
        have hnot := (List.nodup_cons.mp hmid).1
        rcases List.mem_append.mp hp' with ha | hc
        · exact hnot (List.mem_append.mpr (Or.inl (heq ▸ List.mem_map_of_mem ha)))
        · rcases List.mem_cons.mp hc with rfl | hb
          · exact hne rfl
          · exact hnot (List.mem_append.mpr (Or.inr (heq ▸ List.mem_map_of_mem hb)))
      simp [hits, hp1ne]
    have pickV : tally sT (visit p.1 i) = hits (sign p.2.2 p.2.1) i := by
      obtain ⟨a, b, hgp⟩ := List.mem_iff_append.mp hp
      have nd := ok3.1; rw [hgp] at nd
      simp only [List.map_append, List.map_cons] at nd
      have hnot := (List.nodup_cons.mp ((List.perm_middle (l₁ := a.map Prod.fst) (a := p.1) (l₂ := b.map Prod.fst)).nodup_iff.mp nd)).1
      rw [show tally sT (visit p.1 i) = total (adjState (fun j => [(j, false)]) (a ++ p :: b)) (fun u => u.pay (visit p.1 i)) by
        simp [sT, hgp, tally]]
      simp only [adjState, List.map_append, List.map_cons, app, cons]
      rw [zeros (fun u hu => by
            obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hu
            have hne : p' ≠ p := fun e => by subst e; exact hnot (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hp')))
            rw [visits, all0 p' (by rw [hgp]; simp [hp']) hne, Nat.zero_mul]),
          zeros (fun u hu => by
            obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hu
            have hne : p' ≠ p := fun e => by subst e; exact hnot (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hp')))
            rw [visits, all0 p' (by rw [hgp]; simp [hp']) hne, Nat.zero_mul])]
      rw [visits]; simp [hits]
    have pickM : tally sT (cellMiss (tr h) p.1 i) = total (sign p.2.2 p.2.1) (byCol (tr h) i (p.1, false)) := by
      obtain ⟨a, b, hgp⟩ := List.mem_iff_append.mp hp
      have nd := ok3.1; rw [hgp] at nd
      simp only [List.map_append, List.map_cons] at nd
      have hnot := (List.nodup_cons.mp ((List.perm_middle (l₁ := a.map Prod.fst) (a := p.1) (l₂ := b.map Prod.fst)).nodup_iff.mp nd)).1
      rw [show tally sT (cellMiss (tr h) p.1 i) = total (adjState (fun j => [(j, false)]) (a ++ p :: b)) (fun u => u.pay (cellMiss (tr h) p.1 i)) by
        simp [sT, hgp, tally]]
      simp only [adjState, List.map_append, List.map_cons, app, cons]
      rw [zeros (fun u hu => by
            obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hu
            have hne : p' ≠ p := fun e => by subst e; exact hnot (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hp')))
            have le : (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)).pay (cellMiss (tr h) p.1 i) ≤
                (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)).pay (visit p.1 i) := by
              have := visitSplit (tr h) (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)) p.1 i; omega
            rw [visits, all0 p' (by rw [hgp]; simp [hp']) hne, Nat.zero_mul] at le; omega),
          zeros (fun u hu => by
            obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hu
            have hne : p' ≠ p := fun e => by subst e; exact hnot (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hp')))
            have le : (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)).pay (cellMiss (tr h) p.1 i) ≤
                (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)).pay (visit p.1 i) := by
              have := visitSplit (tr h) (Panel.mk [(p'.1, false)] (sign p'.2.2 p'.2.1)) p.1 i; omega
            rw [visits, all0 p' (by rw [hgp]; simp [hp']) hne, Nat.zero_mul] at le; omega)]
      have selfM : (Panel.mk [(p.1, false)] (sign p.2.2 p.2.1)).pay (cellMiss (tr h) p.1 i) =
          total (sign p.2.2 p.2.1) (byCol (tr h) i (p.1, false)) := by
        unfold Panel.pay cellMiss byCol; simp [pin]
      rw [selfM]; omega
    change hits (sign p.2.2 p.2.1) i = 1 + 2 * total (sign p.2.2 p.2.1) (byCol (tr h) i (p.1, false))
    omega
  -- Now build Run sT g using row-flipped output wires (sign p.2.2 [(p.1, false)]) so Uses holds directly!
  let sT_raw : State n := gp.map (fun p => Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1)
  have rawUses : Uses sT_raw vT3 := fun t ht => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact ⟨(ok3.2 p hp).1, by simp⟩
  have runRaw : Run sT_raw gT3 := reverseProgram progT3 rawUses
  have convertState : ∀ (l : List (AdjSlot (I n) n)) (rest : State n) (k : Nat),
      Run (l.map (fun p => Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1) ++ rest) k →
      Run (adjState (fun j => [(j, false)]) l ++ rest) k := by
    intro l
    induction l with
    | nil => intro rest k r; exact r
    | cons p l ih =>
      intro rest k r
      simp only [List.map_cons, adjState, List.cons_append] at r ⊢
      have r1 : Run (Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1 :: (adjState (fun j => [(j, false)]) l ++ rest)) k := by
        have p1 := List.perm_middle (l₁ := l.map (fun q => Panel.mk (sign q.2.2 [(q.1, false)]) q.2.1))
          (a := Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1) (l₂ := rest)
        have p2 := List.perm_middle (l₁ := adjState (fun j => [(j, false)]) l)
          (a := Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1) (l₂ := rest)
        exact Run.reorder p2.symm (ih (Panel.mk (sign p.2.2 [(p.1, false)]) p.2.1 :: rest) k
          (Run.reorder p1 r))
      exact moveSign p.2.2 [(p.1, false)] p.2.1 r1
  have runT : Run sT gT3 := by
    have := convertState gp [] gT3 (by simpa [sT_raw] using runRaw)
    simpa [sT] using this
  have hgLe : gT3 ≤ g := by
    have hsLen : s.length = n := tgt.1
    omega
  have liftRun : ∀ (d : Nat), Run sT (gT3 + d) := by
    intro d
    induction d with
    | zero => exact runT
    | succ d ih => exact Run.extra ih
  exact ⟨sT, targetT, tallyEq, by rw [show g = gT3 + (g - gT3) by omega]; exact liftRun (g - gT3)⟩

end S07
