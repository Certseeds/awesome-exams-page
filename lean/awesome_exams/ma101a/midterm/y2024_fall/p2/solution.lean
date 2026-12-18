module

public import awesome_exams.ma101a.midterm.y2024_fall.p2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p2

open Filter
open scoped Topology

public section

/-- 第 2 题：用 ε-δ 定义证明 $\lim_{x\to 0^+}\sqrt{6x-x^2}=0$。

对 $\varepsilon>0$ 取 $\delta=\min 6\,(\varepsilon^2/6)$；当 $0<x<\delta$ 时
$0\le 6x-x^2\le 6x<\varepsilon^2$，故
$0\le\sqrt{6x-x^2}\le\sqrt{6x}<\varepsilon$。 -/
theorem p2 : p2_stmt := by
  unfold p2_stmt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 6 (ε ^ 2 / 6), ?_, ?_⟩
  · exact lt_min (by norm_num) (by positivity)
  intro x hx hdist
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hxlt : x < min 6 (ε ^ 2 / 6) := by
    simpa [Real.dist_eq, abs_of_pos hx0] using hdist
  have hx6 : x < 6 := lt_of_lt_of_le hxlt (min_le_left _ _)
  have hxε : x < ε ^ 2 / 6 := lt_of_lt_of_le hxlt (min_le_right _ _)
  have hrad_nonneg : 0 ≤ 6 * x - x ^ 2 := by
    have h1 : 0 < x * (6 - x) := mul_pos hx0 (by linarith)
    have h2 : x * (6 - x) = 6 * x - x ^ 2 := by ring
    linarith
  have hrad_le : 6 * x - x ^ 2 ≤ 6 * x := by
    linarith [sq_nonneg x]
  have h6x_lt : 6 * x < ε ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (6 * x - x ^ 2) ≤ Real.sqrt (6 * x) :=
    Real.sqrt_le_sqrt hrad_le
  have hsqrt_lt : Real.sqrt (6 * x) < ε := by
    rw [Real.sqrt_lt' hε]
    exact h6x_lt
  have hnonneg : 0 ≤ Real.sqrt (6 * x - x ^ 2) := Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hsqrt_le hsqrt_lt

end

end awesome_exams.ma101a.midterm.y2024_fall.p2
