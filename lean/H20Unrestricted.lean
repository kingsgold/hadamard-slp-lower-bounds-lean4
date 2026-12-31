import Transpose
import H20Scattered
import H20SameCol
import H20SingleCell

set_option autoImplicit false
namespace H20

open S07

theorem zeroOthersOfTwo {n : Nat} (f : I n → Nat) (i0 : I n)
    (hsum : total (U n) f ≤ 2) (h2 : 2 ≤ f i0) :
    ∀ i, i ≠ i0 → f i = 0 := by
  intro i hi
  have split : f i0 + f i ≤ total (U n) f := by
    have nd : (U n).Nodup := List.nodup_finRange n
    have hi0 : i0 ∈ U n := List.mem_finRange i0
    obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hi0
    rw [hab, app, cons]
    have him : i ∈ a ++ b := by
      have hm : i ∈ U n := List.mem_finRange i
      rw [hab] at hm
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | h2'
      · exact Or.inl h1
      · exact absurd rfl hi
      · exact Or.inr h2'
    have le := term (a ++ b) f him
    rw [app] at le
    omega
  omega

theorem integer100_unrestricted {v : List (Wire 20)} {g : Nat} {h : M 20} {s : State 20}
    (orthogonal : Had 20 10 h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (errors : tally s (miss h) ≤ 2) : 100 ≤ g := by
  have tgt := integerToTarget matrix
  by_cases hrow : ∀ i : I 20, tally s (byRow h i) ≤ 1
  · by_cases hcol : ∀ j : I 20, tally s (byCol h j) ≤ 1
    · exact H20Scattered.scattered100 orthogonal tgt ⟨errors, hrow, hcol⟩
        (reverseProgram program outputs)
    · have exCol : ∃ j0 : I 20, 2 ≤ tally s (byCol h j0) := by
        apply Classical.byContradiction; intro hno; apply hcol; intro j
        apply Nat.le_of_not_gt; intro hgt; exact hno ⟨j, hgt⟩
      obtain ⟨j0, hj0⟩ := exCol
      have hother := zeroOthersOfTwo (fun j => tally s (byCol h j)) j0
        (by rw [tallyColSplit]; exact errors) hj0
      exact H20SameCol.sameCol100 orthogonal tgt ⟨errors, hrow, hother⟩
        (reverseProgram program outputs)
  · have exRow : ∃ i0 : I 20, 2 ≤ tally s (byRow h i0) := by
      apply Classical.byContradiction; intro hno; apply hrow; intro i
      apply Nat.le_of_not_gt; intro hgt; exact hno ⟨i, hgt⟩
    obtain ⟨i0, hi0⟩ := exRow
    have hotherRow := zeroOthersOfTwo (fun i => tally s (byRow h i)) i0
      (by rw [tallyRowSplit]; exact errors) hi0
    by_cases hcol : ∀ j : I 20, tally s (byCol h j) ≤ 1
    · obtain ⟨sT, tgtT, tallyEq, runT⟩ := transposeProgram program outputs tgt
      obtain ⟨hmT, hrT, hcT, _⟩ := tallyTr h tallyEq
      have hhT : Had 20 10 (tr h) := ⟨orthogonal.2, orthogonal.1⟩
      have scT : H20SameCol.SameCol (tr h) i0 sT :=
        ⟨by rw [hmT]; exact errors,
         fun j => by rw [hrT j]; exact hcol j,
         fun i hi => by rw [hcT i]; exact hotherRow i hi⟩
      exact H20SameCol.sameCol100 hhT tgtT scT runT
    · have exCol : ∃ j0 : I 20, 2 ≤ tally s (byCol h j0) := by
        apply Classical.byContradiction; intro hno; apply hcol; intro j
        apply Nat.le_of_not_gt; intro hgt; exact hno ⟨j, hgt⟩
      obtain ⟨j0, hj0⟩ := exCol
      have hotherCol := zeroOthersOfTwo (fun j => tally s (byCol h j)) j0
        (by rw [tallyColSplit]; exact errors) hj0
      have h101 := H20SingleCell.singleCell101 orthogonal program outputs matrix
        ⟨hotherRow, hotherCol, by
          have := term (U 20) (fun i => tally s (byRow h i)) (List.mem_finRange i0)
          rw [tallyRowSplit] at this; omega⟩
      omega

theorem necessary99_unrestricted {v : List (Wire 20)} {g : Nat} {h : M 20} {s : State 20}
    (orthogonal : Had 20 10 h) (program : Built v g) (outputs : Uses s v)
    (matrix : IntegerTarget h s) (few : g ≤ 99) :
    3 ≤ tally s (miss h) := by
  apply Classical.byContradiction
  intro hno
  have := integer100_unrestricted orthogonal program outputs matrix (by omega)
  omega

end H20
