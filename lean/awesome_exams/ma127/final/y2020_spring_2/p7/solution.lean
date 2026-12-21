module

public import awesome_exams.ma127.final.y2020_spring_2.p7.statement

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p7

public section

private lemma cast_choose_two_add_two (n : ℕ) :
    ((n + 2).choose 2 : ℝ) = (((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem p7 : p7_stmt := by
  constructor
  · intro x hx
    unfold powerSeriesTerm7 maclaurinCoeff7
    have hnorm : ‖(-x : ℝ)‖ < 1 := by simpa [Real.norm_eq_abs] using hx
    have hsum := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := -x) hnorm
    convert hsum using 1
    · ext n
      have hneg : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by
        conv_lhs => rw [← neg_one_mul x]
        rw [mul_pow]
      rw [cast_choose_two_add_two n, hneg]
      ring
    · ring
  · intro x hx hsum
    have hzero := hsum.tendsto_atTop_zero
    have hnorm_zero :
        Filter.Tendsto (fun n : ℕ => |maclaurinCoeff7 n * x ^ n|)
          Filter.atTop (nhds 0) := by
      simpa [Real.norm_eq_abs] using hzero.norm
    have hlt : ∀ᶠ n : ℕ in Filter.atTop, |maclaurinCoeff7 n * x ^ n| < 1 :=
      hnorm_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨n, hn⟩ := hlt.exists
    have hge : 1 ≤ |maclaurinCoeff7 n * x ^ n| := by
      unfold maclaurinCoeff7
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hcoef_pos : 0 ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2 := by positivity
      rw [abs_of_nonneg hcoef_pos]
      have hcoef_ge : (1 : ℝ) ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hpow_ge : (1 : ℝ) ≤ |x| ^ n := one_le_pow₀ hx
      nlinarith
    linarith

end

end awesome_exams.ma127.final.y2020_spring_2.p7
