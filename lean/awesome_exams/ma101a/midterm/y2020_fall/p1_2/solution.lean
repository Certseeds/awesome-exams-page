module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_2.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_2

open Filter
open scoped Topology

public section

/-- 反例函数：`t < 0` 时取 `1`，`t ≥ 0` 时取 `0`。 -/
private noncomputable def step : ℝ → ℝ := fun t => if t < 0 then 1 else 0

/-- `step` 在非负点处取 `0`。 -/
private lemma step_nonneg (t : ℝ) (ht : 0 ≤ t) : step t = 0 := by
  simp [step, not_lt.mpr ht]

/-- `step` 在负点处取 `1`。 -/
private lemma step_neg (t : ℝ) (ht : t < 0) : step t = 1 := by
  simp [step, ht]

/-- 差商 `(step (0 + h^2) - step 0) / h^2` 沿 `h → 0`（`h ≠ 0`）恒等于 `0`，
故极限存在且等于 `0`。 -/
private lemma tendsto_step_diff_quot :
    Tendsto (fun h : ℝ => (step (0 + h ^ 2) - step 0) / (h ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  have hEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ => (step (0 + h ^ 2) - step 0) / (h ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    rw [step_nonneg (0 + h ^ 2) (by linarith), step_nonneg 0 le_rfl]
    simp
  exact tendsto_const_nhds.congr' hEq

/-- `step` 在 `0` 处不连续：取 `ε = 1/2`，任意 `δ > 0` 都有
`t = -δ/2` 满足 `|t - 0| < δ` 但 `|step t - step 0| = 1 ≥ 1/2`。 -/
private lemma not_continuousAt_step : ¬ ContinuousAt step 0 := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  have hmem : dist (-(δ / 2)) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have hclose := hball hmem
  rw [step_neg (-(δ / 2)) (by linarith), step_nonneg 0 le_rfl, Real.dist_eq, sub_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hclose
  linarith

/-- 第 1 题 (1-2)：原全称断言不成立。取 `x = 0` 与阶跃函数 `step`：
差商沿 `h → 0`（`h ≠ 0`）恒为 `0`，极限存在；但 `step` 在 `0` 处不连续。 -/
theorem p1_2 : p1_2_stmt := by
  intro h
  exact not_continuousAt_step (h step 0 ⟨0, tendsto_step_diff_quot⟩)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_2
