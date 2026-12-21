module

public import awesome_exams.ma127.final.y2020_spring_2.p8.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p8

public section

private lemma xy_sq_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    27 * x * y ^ 2 ≤ 4 * (x + y) ^ 3 := by
  have hid : 4 * (x + y) ^ 3 - 27 * x * y ^ 2 = (2 * x - y) ^ 2 * (x + 4 * y) := by
    ring
  have hnonneg : 0 ≤ (2 * x - y) ^ 2 * (x + 4 * y) := by
    apply mul_nonneg (sq_nonneg _)
    linarith
  linarith

theorem p8 : p8_stmt := by
  unfold p8_stmt region8 f8
  constructor
  · rintro ⟨x, y⟩ ⟨hx, hy, hsum⟩
    set s := x + y
    have hs0 : 0 ≤ s := by linarith
    have hxy : 27 * x * y ^ 2 ≤ 4 * s ^ 3 := xy_sq_bound hx hy
    by_cases h4 : s ≤ 4
    · have h4' : 0 ≤ 4 - s := by linarith
      have hB : 27 * (x * y ^ 2 * (4 - s)) ≤ 4 * s ^ 3 * (4 - s) := by
        have h := mul_le_mul_of_nonneg_right hxy h4'
        linarith
      have hs_bound : s ^ 3 * (4 - s) ≤ 27 := by
        have hid : 27 - s ^ 3 * (4 - s) = (s - 3) ^ 2 * (s ^ 2 + 2 * s + 3) := by
          ring
        have hnonneg : 0 ≤ (s - 3) ^ 2 * (s ^ 2 + 2 * s + 3) := by
          apply mul_nonneg (sq_nonneg _)
          nlinarith [sq_nonneg s, hs0]
        linarith
      have h4s : 4 * s ^ 3 * (4 - s) ≤ 108 := by
        nlinarith [hs_bound]
      have hf_eq : 4 * x * y ^ 2 - x ^ 2 * y ^ 2 - x * y ^ 3 = x * y ^ 2 * (4 - s) := by
        rw [show s = x + y from rfl]
        ring
      linarith
    · have hs4 : 4 ≤ s := by linarith
      have hxy2 : 0 ≤ x * y ^ 2 := mul_nonneg hx (sq_nonneg y)
      have hnonpos : x * y ^ 2 * (4 - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hxy2 (by linarith)
      have hf_eq : 4 * x * y ^ 2 - x ^ 2 * y ^ 2 - x * y ^ 3 = x * y ^ 2 * (4 - s) := by
        rw [show s = x + y from rfl]
        ring
      linarith
  · constructor
    · refine ⟨(1, 2), by norm_num [region8], by norm_num [f8]⟩
    · constructor
      · rintro ⟨x, y⟩ ⟨hx, hy, hsum⟩
        set s := x + y
        have hs0 : 0 ≤ s := by linarith
        have hxy : 27 * x * y ^ 2 ≤ 4 * s ^ 3 := xy_sq_bound hx hy
        by_cases h4 : s ≤ 4
        · have hxy2 : 0 ≤ x * y ^ 2 := mul_nonneg hx (sq_nonneg y)
          have hnonneg : 0 ≤ x * y ^ 2 * (4 - s) :=
            mul_nonneg hxy2 (by linarith)
          have hf_eq : 4 * x * y ^ 2 - x ^ 2 * y ^ 2 - x * y ^ 3 = x * y ^ 2 * (4 - s) := by
            rw [show s = x + y from rfl]
            ring
          linarith
        · have hs4 : 4 ≤ s := by linarith
          have hB : 27 * (x * y ^ 2 * (s - 4)) ≤ 4 * s ^ 3 * (s - 4) := by
            have h := mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ s - 4)
            linarith
          have hs_bound : s ^ 3 * (s - 4) ≤ 432 := by
            have hid : 432 - s ^ 3 * (s - 4) = (6 - s) * (s ^ 3 + 2 * s ^ 2 + 12 * s + 72) := by
              ring
            have hpoly : 0 ≤ s ^ 3 + 2 * s ^ 2 + 12 * s + 72 := by
              nlinarith [pow_nonneg hs0 3, sq_nonneg s, hs0]
            have hnonneg : 0 ≤ (6 - s) * (s ^ 3 + 2 * s ^ 2 + 12 * s + 72) :=
              mul_nonneg (by linarith) hpoly
            linarith
          have h4s : 4 * s ^ 3 * (s - 4) ≤ 1728 := by
            nlinarith [hs_bound]
          have hprod : x * y ^ 2 * (s - 4) ≤ 64 := by
            linarith
          have hf_eq : 4 * x * y ^ 2 - x ^ 2 * y ^ 2 - x * y ^ 3 =
              -(x * y ^ 2 * (s - 4)) := by
            rw [show s = x + y from rfl]
            ring
          linarith
      · refine ⟨(2, 4), by norm_num [region8], by norm_num [f8]⟩

end

end awesome_exams.ma127.final.y2020_spring_2.p8
