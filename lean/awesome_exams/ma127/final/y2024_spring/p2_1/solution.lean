module

public import awesome_exams.ma127.final.y2024_spring.p2_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p2_1

open Filter
open scoped Topology

public section

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  have hlim : Tendsto (fun n : ℕ => (2024 : ℝ) ^ (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (2024 : ℝ)) (f := atTop)).rpow
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Or.inl (by norm_num : (2024 : ℝ) ≠ 0))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    have hbase : 1 ≤ 2024 * (Real.sin ((n : ℝ) + 1)) ^ 2 +
        (Real.cos ((n : ℝ) + 1)) ^ 2 := by
      have hsin := Real.sin_sq_le_one ((n : ℝ) + 1)
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) + 1)
      nlinarith
    have hx := Real.one_le_rpow hbase (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
    simpa [seq21] using hx
  · intro n
    have hbase : 2024 * (Real.sin ((n : ℝ) + 1)) ^ 2 +
        (Real.cos ((n : ℝ) + 1)) ^ 2 ≤ 2024 := by
      have hsin : Real.sin ((n : ℝ) + 1) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) + 1)
      nlinarith
    have hbase0 : 0 ≤ 2024 * (Real.sin ((n : ℝ) + 1)) ^ 2 +
        (Real.cos ((n : ℝ) + 1)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) + 1)
      nlinarith
    have hx := Real.rpow_le_rpow hbase0 hbase (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
    simpa [seq21] using hx

end

end awesome_exams.ma127.final.y2024_spring.p2_1
