module

public import awesome_exams.ma127.midterm.y2019_spring.p2_3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_3

open Filter
open scoped Topology

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  intro a ha
  have hg : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    exact h
  have hbound : ∀ᶠ n in atTop, ‖(-1 : ℝ) ^ n * (a n) ^ 2‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨h0, h1⟩ := ha n hn
    have hle : (a n) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ h0 h1 2
    calc
      ‖(-1 : ℝ) ^ n * (a n) ^ 2‖ = (a n) ^ 2 := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (a n))]
        simp
      _ ≤ (1 / (n : ℝ)) ^ 2 := hle
      _ = (1 : ℝ) / (n : ℝ) ^ 2 := by field_simp
  exact Summable.of_norm_bounded_eventually_nat hg hbound

end

end awesome_exams.ma127.midterm.y2019_spring.p2_3
