import Flow
set_option autoImplicit false
namespace H20

theorem freeLeaf {t : Panel} {h : M} (hw : t.c.length = 1) : t.cost h = 0 := by
  simp only [Panel.cost,hw,zeroPrice]

theorem zeros {α : Type} {l : List α} {f : α → Nat} (he : ∀ a ∈ l, f a = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,he _ (by simp),ih (fun a ha => he _ (by simp [ha])),Nat.zero_add]

theorem account {h : M} {m : I → I → Nat} (hh : Had h)
    (mx : Sparse m) (my : Sparse (fun j i => m i j))
    {s : State} {g : Nat} (run : Run s g) (fit : Fits h m (tally s)) :
    bill h s ≤ 60*g := by
  induction run with
  | done leaf =>
    exact Nat.le_of_eq (zeros (fun t ht => freeLeaf (leaf t ht)))
  | reorder same _ ih =>
    rw [show bill h _ = bill h _ from permTotal same (Panel.cost h)]
    exact ih (transfer fit (fun q _ => permTotal same (fun t => t.pay q)))
  | change width uses paths _ ih =>
    specialize ih (transfer fit (fun q hq => by simp only [tally,cons,paths q hq]))
    simpa only [bill,cons,Panel.cost,←width,←uses,←paths _ (stableMiss h)] using ih
  | @share r t c s g a b d' _ ih =>
    have after : Fits h m (tally (⟨r++t,c⟩::s)) := transfer fit (fun q _ => by
      simp only [tally,cons,payR,Nat.add_assoc])
    have pay := shareCost hh mx my a b d' (part after (by simp))
      (part fit (by simp)) (part fit (by simp))
    specialize ih after
    simp only [bill, cons] at ih ⊢
    omega
  | @gate r x y s g a b d' _ ih =>
    have after : Fits h m (tally (⟨r,x⟩::⟨r,y⟩::s)) := transfer fit (fun q _ => by
      simp only [tally,cons,payC,Nat.add_assoc])
    have pay := gateCost hh mx my a b d' (part fit (by simp))
      (part after (by simp)) (part after (by simp))
    specialize ih after
    simp only [bill,cons] at ih ⊢
    omega
  | extra _ ih => specialize ih fit; omega
end H20
