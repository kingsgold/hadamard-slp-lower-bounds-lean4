import Geometry
set_option autoImplicit false
namespace H20

theorem support {xs : List S} (hs : Simple xs) (f : I → Nat)
    (h : ∀ y ∈ xs, f y.1 ≥ 1) : xs.length ≤ total U f := by
  rw [← mass]
  apply mono
  intro i
  have he : hits xs i = 0 ∨ ∃ a ∈ xs, a.1 = i := by
    induction xs with
    | nil => exact Or.inl rfl
    | cons x xs ih =>
      by_cases e : x.1 = i
      · exact Or.inr ⟨x,by simp,e⟩
      rcases ih (simpleTail hs).1 (fun z hz => h z (by simp [hz])) with t|⟨y,hy,he⟩
      · left; simp [hits, e] at t ⊢; exact t
      · exact Or.inr ⟨y,by simp [hy],he⟩
  rcases he with t|⟨a,ha,rfl⟩
  · omega
  · exact Nat.le_trans (hs _) (h a ha)

theorem match2 {h : M} {r c : List S} (bal : Balanced h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 2 ≤ r.length) :
    c.length ≤ 10 := by
  match r with
  | a::b::_ =>
    have ab := (simpleTail hs).2 b (by simp)
    have bound := support hc (fun i => if bit h a i = bit h b i then 1 else 0)
      (fun y hy => by simp [hf a (by simp) y hy,hf b (by simp) y hy])
    have eq := plus U (fun i => if bit h a i = bit h b i then 1 else 0)
        (fun i => d (bit h a i) (bit h b i))
    have one : (fun i => (if bit h a i = bit h b i then 1 else 0) +
        d (bit h a i) (bit h b i)) = fun _ => 1 := by
      funext i; unfold d; split <;> rfl
    rw [one,bal a b ab] at eq
    have e : total U (fun _ => 1) = 20 := by decide +kernel
    rw [e] at eq
    have lim : c.length + 10 ≤ 20 := Nat.le_trans (Nat.add_le_add_right bound 10) (Nat.le_of_eq eq.symm)
    omega
  | [] | [_] => simp at m

theorem match3 {h : M} {r c : List S} (bal : Balanced h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 3 ≤ r.length) :
    c.length ≤ 5 := by
  match r with
  | a::b::z::_ =>
    obtain ⟨hs',ha⟩ := simpleTail hs
    obtain ⟨_,hb⟩ := simpleTail hs'
    have bound := support hc (fun i => same3 (bit h a i) (bit h b i) (bit h z i))
      (fun y hy => by simp [same3,hf a (by simp) y hy,hf b (by simp) y hy,hf z (by simp) y hy])
    have eq := threeSum (bit h a) (bit h b) (bit h z) U
    rw [bal a b (ha _ (by simp)),bal a z (ha _ (by simp)),bal b z (hb _ (by simp))] at eq
    have : U.length = 20 := by decide +kernel
    omega
  | [] | [_] | [_,_] => simp at m

theorem match4 {h : M} {r c : List S} (bal : Balanced h)
    (hs : Simple r) (hc : Simple c) (hf : Flat h r c) (m : 4 ≤ r.length) :
    c.length ≤ 4 := by
  match r with
  | a::b::z::e::_ =>
    obtain ⟨hs',ha⟩ := simpleTail hs
    obtain ⟨hs'',hb⟩ := simpleTail hs'
    obtain ⟨_,hz⟩ := simpleTail hs''
    have bound := support hc (fun i => same4 (bit h a i) (bit h b i) (bit h z i) (bit h e i))
      (fun y hy => by simp [same4,hf a (by simp) y hy,hf b (by simp) y hy,
        hf z (by simp) y hy, hf e (by simp) y hy])
    have eq := fourSum (bit h a) (bit h b) (bit h z) (bit h e) U
    rw [bal a b (ha _ (by simp)),bal a z (ha _ (by simp)),bal b z (hb _ (by simp)),
        bal a e (ha _ (by simp)),bal b e (hb _ (by simp)),bal z e (hz _ (by simp))] at eq
    have : U.length = 20 := by decide +kernel
    by_cases ok : c.length ≤ 4
    · exact ok
    obtain ⟨i,ai,bi,zi,ei⟩ := fifth a.1 b.1 z.1 e.1
    let t : S := (i,false)
    have test := closed (bit h a) (bit h b) (bit h z) (bit h e) (bit h t) U (by omega)
    rw [bal a t ai,bal b t bi,bal z t zi,bal e t ei] at test
    omega
  | [] | [_] | [_,_] | [_,_,_] => simp at m

def cap (w : Nat) : Nat :=
  if w ≤ 2 then 10 else if w = 3 then 5 else if w = 4 then 4 else
  if w = 5 then 3 else if w ≤ 10 then 2 else 1

theorem flatCap {h : M} {r c : List S} (hh : Had h) (hr : Simple r) (hc : Simple c)
    (hf : Flat h r c) (wc : 2 ≤ c.length) : r.length ≤ cap c.length := by
  have a := match2 hh.1 hr hc hf
  have b := match3 hh.1 hr hc hf
  have d' := match4 hh.1 hr hc hf
  have e := match2 hh.2 hc hr (reverseFlat hf)
  have f := match3 hh.2 hc hr (reverseFlat hf)
  have g := match4 hh.2 hc hr (reverseFlat hf)
  unfold cap
  repeat' first | split | omega

def miss (h : M) (x y : S) : Nat := d (bit h x y.1) y.2
def err (h : M) (r c : List S) : Nat := total r (fun x => total c (miss h x))

theorem err_tr (h : M) (r c : List S) : err (tr h) c r = err h r c := by
  unfold err
  rw [swap]
  have sym : ∀ a b c : Bool, d (a ^^ b) c = d (a ^^ c) b := by decide
  simp only [miss,bit,tr,sym (h _ _) _ _]
  rfl

theorem cleanRow {h : M} {x : S} {c : List S} (hz : total c (miss h x) = 0) :
    ∀ y ∈ c, bit h x y.1 = y.2 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    simp only [cons] at hz
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · by_cases e : bit h x y.1 = y.2
      · exact e
      · simp [miss,d,e] at hz
    · exact ih (by omega) y hy

theorem removeErrors (h : M) (c : List S) (r : List S) :
    ∃ rs, Flat h rs c ∧ (∀ i, hits rs i ≤ hits r i) ∧ r.length ≤ rs.length + err h r c := by
  induction r with
  | nil => exact ⟨[], by simp [Flat], fun i => Nat.le_refl _, by simp⟩
  | cons x r ih =>
    obtain ⟨rs,good,sub,sz⟩ := ih
    have eq : err h (x::r) c = total c (miss h x) + err h r c := cons _ _ _
    by_cases hz : total c (miss h x) = 0
    · refine ⟨x::rs,?_,?_,by rw [eq]; simp only [List.length_cons]; omega⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact cleanRow hz
        · exact good a ha
      · intro i; simp only [hits,cons]; exact Nat.add_le_add_left (sub i) _
    · refine ⟨rs,good,?_,by rw [eq]; simp only [List.length_cons]; omega⟩
      intro i
      specialize sub i
      simp only [hits,cons] at *
      omega

theorem damagedCap {h : M} {r c : List S} (hh : Had h) (hr : Simple r) (hc : Simple c)
    (wc : 2 ≤ c.length) : r.length ≤ cap c.length + err h r c := by
  obtain ⟨rs,good,sub,sz⟩ := removeErrors h c r
  have := flatCap hh (fun i => Nat.le_trans (sub i) (hr i)) hc good wc
  omega
end H20
