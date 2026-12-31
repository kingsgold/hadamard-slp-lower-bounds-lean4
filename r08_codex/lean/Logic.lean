import Init
namespace Cut

-- A column of this incidence system is a tile, or a filler for one unused token.
abbrev System := Nat → Nat

def hits (m : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (m.testBit j).toNat + hits m js

theorem one {m a : Nat} {xs : List Nat} (h : a ∈ xs) (p : m.testBit a = true) :
    1 ≤ hits m xs := by
  induction xs with
  | nil => simp at h
  | cons j js ih =>
    simp only [hits]
    rcases List.mem_cons.mp h with e | e
    · subst j; simp [p]
    · specialize ih e; omega

theorem someHit {m : Nat} {xs : List Nat} (h : hits m xs = 1) :
    ∃ a ∈ xs, m.testBit a = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons j js ih =>
    cases e : m.testBit j with
    | true => exact ⟨j,by simp,e⟩
    | false =>
      simp [hits,e] at h
      obtain ⟨a,ha,he⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,he⟩

theorem uniqueHit {m a b : Nat} {xs : List Nat} (h : hits m xs ≤ 1)
    (ha : a ∈ xs) (pa : m.testBit a = true)
    (hb : b ∈ xs) (pb : m.testBit b = true) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons j js ih =>
    rw [hits] at h
    rcases List.mem_cons.mp ha with e | e <;> rcases List.mem_cons.mp hb with f | f
    · exact e.trans f.symm
    · subst j; have := one f pb; simp [pa] at h; omega
    · subst j; have := one e pa; simp [pb] at h; omega
    · exact ih (by omega) e f

-- Resources 0..159 must be filled. Marks 160..175 are optional.
-- Rows 176..178 charge one unit each for penalties >= 1, >= 2, >= 3.
def loss (f : System) (xs : List Nat) :=
  hits (f 176) xs + hits (f 177) xs + hits (f 178) xs

structure Packing (f : System) (xs : List Nat) : Prop where
  full : ∀ i, i < 160 → hits (f i) xs = 1
  marks : ∀ i, 160 ≤ i → i < 176 → hits (f i) xs ≤ 1

def Safe (xs : List Nat) (ban : Nat) := ∀ j ∈ xs, ban.testBit j = false

-- Row numbers are untrusted hints for propagating a true variable.
def kill (f : System) (j : Nat) : List Nat → Nat
  | [] => 0
  | i::is =>
      let u := kill f j is
      if i < 177 ∧ (f i).testBit j then (f i ^^^ 2^j) ||| u else u

theorem propagate {f : System} {xs : List Nat}
    (h : Packing f xs) (low : loss f xs ≤ 1) {j : Nat} (hj : j ∈ xs)
    (is : List Nat) : Safe xs (kill f j is) := by
  intro k hk
  induction is with
  | nil => simp [kill]
  | cons i is ih =>
    rw [kill]
    split
    · rename_i e
      have hu : hits (f i) xs ≤ 1 := by
        by_cases a : i < 160
        · exact Nat.le_of_eq (h.full _ a)
        by_cases b : i < 176
        · exact h.marks i (by omega) b
        have eq : i = 176 := by omega
        subst i; unfold loss at low; omega
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, ih]
      by_cases p : j = k
      · subst k; simp [e.2]
      · have z : (f i).testBit k = false := by
          cases v : (f i).testBit k
          · rfl
          · exact False.elim (p (uniqueHit hu hj e.2 hk v))
        simp [z,p]
    · exact ih

inductive Proof where
  | stop (row : Nat)
  | split (var : Nat) (rows : List Nat) (yes no : Proof)

def verify (f : System) : Proof → Nat → Bool
  | .stop i, ban => decide (i < 160) && ((f i &&& ban) == f i)
  | .split j is y n, ban =>
      verify f y (ban ||| kill f j is) && verify f n (ban ||| 2^j)

theorem unsat {f : System} {xs : List Nat} (h : Packing f xs) (low : loss f xs ≤ 1)
    (p : Proof) (ban : Nat) (safe : Safe xs ban) (ok : verify f p ban = true) : False := by
  induction p generalizing ban with
  | stop i =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨j,hj,e⟩ := someHit (h.full _ ok.1)
    have eq := congrArg (fun z : Nat => z.testBit j) ok.2
    simp [Nat.testBit_and,e,safe j hj] at eq
  | split j is y n ihy ihn =>
    simp only [verify,Bool.and_eq_true] at ok
    by_cases b : j ∈ xs
    · apply ihy _ _ ok.1
      intro k hk
      rw [Nat.testBit_or,safe k hk,propagate h low b is k hk]
      rfl
    · apply ihn _ _ ok.2
      intro k hk
      have ne : j ≠ k := by intro e; subst k; exact b hk
      simp [Nat.testBit_or,safe k hk,ne]

theorem lossBound {f : System} {xs : List Nat} (h : Packing f xs)
    (nested : f 177 &&& f 176 = f 177)
    (p : Proof) (ok : verify f p (f 177) = true) : 2 ≤ loss f xs := by
  by_cases d : 2 ≤ loss f xs
  · exact d
  have safe : Safe xs (f 177) := by
    intro j hj
    cases e : (f 177).testBit j with
    | false => rfl
    | true =>
      have u := one hj e
      have a := congrArg (fun z : Nat => z.testBit j) nested
      simp [Nat.testBit_and,e] at a
      have v := one hj a
      unfold loss at d
      omega
  exact False.elim (unsat h (by omega) p _ safe ok)
#print axioms lossBound
end Cut
