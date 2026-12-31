import Core

set_option autoImplicit false
namespace S07

def cap20 (w : Nat) : Nat :=
  if w ≤ 2 then 10 else if w = 3 then 5 else if w = 4 then 4 else
  if w = 5 then 3 else if w ≤ 10 then 2 else 1

theorem match2_20 {h : M 20} {r c : List (S 20)} (bal : Balanced 20 10 h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 2 ≤ r.length) :
    c.length ≤ 10 := by
  have := match2Gen bal hs hc hf m; omega

theorem match3_20 {h : M 20} {r c : List (S 20)} (bal : Balanced 20 10 h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 3 ≤ r.length) :
    c.length ≤ 5 := by
  have := match3Gen bal hs hc hf m; omega

theorem match4_20 {h : M 20} {r c : List (S 20)} (bal : Balanced 20 10 h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 4 ≤ r.length) :
    c.length ≤ 4 := by
  have := match4Gen (by decide) (by decide) bal hs hc hf m; omega

theorem flatCap20 {h : M 20} {r c : List (S 20)} (hh : Had 20 10 h)
    (hr : Simple r) (hc : Simple c) (hf : Flat h r c) (wc : 2 ≤ c.length) :
    r.length ≤ cap20 c.length := by
  have a := match2_20 hh.1 hr hc hf
  have b := match3_20 hh.1 hr hc hf
  have d' := match4_20 hh.1 hr hc hf
  have e := match2_20 hh.2 hc hr (reverseFlat hf)
  have f := match3_20 hh.2 hc hr (reverseFlat hf)
  have g := match4_20 hh.2 hc hr (reverseFlat hf)
  unfold cap20
  repeat' first | split | omega

theorem damagedCap20 {h : M 20} {r c : List (S 20)} (hh : Had 20 10 h)
    (hr : Simple r) (hc : Simple c) (wc : 2 ≤ c.length) :
    r.length ≤ cap20 c.length + err h r c := by
  obtain ⟨rs, good, sub, sz⟩ := removeErrors h c r
  have := flatCap20 hh (fun i => Nat.le_trans (sub i) (hr i)) hc good wc
  omega

theorem cap20Limit (w : Nat) : 1 ≤ cap20 w ∧ cap20 w ≤ 10 := by
  unfold cap20
  repeat' first | split | omega

end S07
