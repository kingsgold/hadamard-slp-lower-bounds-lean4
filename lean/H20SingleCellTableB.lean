import H20SingleCellTableA

set_option autoImplicit false
namespace H20SingleCell

open S07

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem tableB_0 : each 5 (testWo true 12 priceB) = true := by decide +kernel
theorem tableB_5 : testWo true 12 priceB 5 = true := by decide +kernel
theorem tableB_6 : testWo true 12 priceB 6 = true := by decide +kernel
theorem tableB_7 : testWo true 12 priceB 7 = true := by decide +kernel
theorem tableB_8 : testWo true 12 priceB 8 = true := by decide +kernel
theorem tableB_9 : testWo true 12 priceB 9 = true := by decide +kernel
theorem tableB_10 : testWo true 12 priceB 10 = true := by decide +kernel
theorem tableB_11 : testWo true 12 priceB 11 = true := by decide +kernel
theorem tableB_12 : testWo true 12 priceB 12 = true := by decide +kernel
theorem tableB_13 : testWo true 12 priceB 13 = true := by decide +kernel
theorem tableB_14 : testWo true 12 priceB 14 = true := by decide +kernel
theorem tableB_15 : testWo true 12 priceB 15 = true := by decide +kernel
theorem tableB_16 : testWo true 12 priceB 16 = true := by decide +kernel
theorem tableB_17 : testWo true 12 priceB 17 = true := by decide +kernel
theorem tableB_18 : testWo true 12 priceB 18 = true := by decide +kernel
theorem tableB_19 : testWo true 12 priceB 19 = true := by decide +kernel

theorem rootB_clean : priceB 19 1 1 0 = 60 := by decide +kernel
theorem rootB_dirty : priceB 19 1 2 1 = 63 := by decide +kernel

theorem woOK_B {wo : Nat} (h : wo ≤ 19) : testWo true 12 priceB wo = true := by
  by_cases h0 : wo < 5
  · exact each_get tableB_0 h0
  match wo, h, h0 with
  | 5, _, _ => exact tableB_5
  | 6, _, _ => exact tableB_6
  | 7, _, _ => exact tableB_7
  | 8, _, _ => exact tableB_8
  | 9, _, _ => exact tableB_9
  | 10, _, _ => exact tableB_10
  | 11, _, _ => exact tableB_11
  | 12, _, _ => exact tableB_12
  | 13, _, _ => exact tableB_13
  | 14, _, _ => exact tableB_14
  | 15, _, _ => exact tableB_15
  | 16, _, _ => exact tableB_16
  | 17, _, _ => exact tableB_17
  | 18, _, _ => exact tableB_18
  | 19, _, _ => exact tableB_19
  | n + 20, h, _ => omega

theorem priceB_zero_wo (k cp cn : Nat) : priceB 0 k cp cn = 0 := rfl
theorem priceB_leaf1 (k : Nat) : priceB 1 k 0 0 = 0 := by
  unfold priceB; change (0 >>> (8 * (k - 1))) &&& 255 = 0; rw [Nat.zero_shiftRight, Nat.zero_and]

theorem priceB_norm (wo k cp cn : Nat) :
    priceB (normChild wo cp cn).1 k (normChild wo cp cn).2.1 (normChild wo cp cn).2.2 =
    priceB wo k cp cn := by
  unfold normChild
  split
  · rename_i h0; subst h0; rfl
  · split
    · rename_i h1 h2; rw [h2.1, h2.2.1, h2.2.2, priceB_leaf1, priceB_zero_wo]
    · rfl

end H20SingleCell
