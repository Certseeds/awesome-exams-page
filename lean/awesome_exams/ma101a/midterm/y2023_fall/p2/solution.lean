module

public import awesome_exams.ma101a.midterm.y2023_fall.p2.statement
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p2

open Filter
open scoped Topology

public section

/-- 第 2 题：$\lim_{n\to\infty}(4n^2+2n+5)/(n^2-3n-1)=4$。
分子分母同除以 $n^2$，用 $1/n\to0$ 与商法则；`n≥4` 时约分恒等。 -/
theorem p2 : p2_stmt := by
  unfold p2_stmt
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := Filter.Tendsto.pow h0 2
    simpa using h
  have hnum : Tendsto
      (fun n : ℕ => 4 + 2 * (1 / (n : ℝ)) + 5 * (1 / (n : ℝ)) ^ 2) atTop
      (𝓝 (4 + 2 * 0 + 5 * 0)) :=
    ((tendsto_const_nhds (x := (4 : ℝ))).add
      (Filter.Tendsto.const_mul 2 h0)).add
      (Filter.Tendsto.const_mul 5 h2)
  have hden : Tendsto
      (fun n : ℕ => 1 - 3 * (1 / (n : ℝ)) - 1 * (1 / (n : ℝ)) ^ 2) atTop
      (𝓝 (1 - 3 * 0 - 1 * 0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Filter.Tendsto.const_mul 3 h0)).sub
      (Filter.Tendsto.const_mul 1 h2)
  have hq := Filter.Tendsto.div hnum hden (by norm_num : (1 : ℝ) - 3 * 0 - 1 * 0 ≠ 0)
  have hval : (4 + 2 * 0 + 5 * 0) / (1 - 3 * 0 - 1 * 0) = (4 : ℝ) := by norm_num
  rw [hval] at hq
  have heq : (fun n : ℕ =>
        (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 5) / ((n : ℝ) ^ 2 - 3 * (n : ℝ) - 1))
      =ᶠ[atTop]
      (fun n : ℕ =>
        (4 + 2 * (1 / (n : ℝ)) + 5 * (1 / (n : ℝ)) ^ 2) /
          (1 - 3 * (1 / (n : ℝ)) - 1 * (1 / (n : ℝ)) ^ 2)) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hn)
    have hden0 : (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1 ≠ 0 := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    field_simp [hn0.ne', hden0]
  exact Filter.Tendsto.congr' heq.symm hq

end

end awesome_exams.ma101a.midterm.y2023_fall.p2
