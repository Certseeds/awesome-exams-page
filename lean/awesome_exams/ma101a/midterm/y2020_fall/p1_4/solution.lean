module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_4.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_4

public section

/-!
# MA101a 2020 秋 期中 第 1-4 题：解答

原断言“在 $[a,b]$ 上连续、在 $(a,b)$ 上可导的函数，
其导数在 $(a,b)$ 上有界”为假。取反例 $a = 0$、$b = 1$、$f(x) = \sqrt{x}$：
- `Real.continuous_sqrt` 给出 $\sqrt{\cdot}$ 在 $[0, 1]$ 上连续；
- 对 $x \in (0, 1)$，`Real.hasDerivAt_sqrt` 给出 $\sqrt{\cdot}$ 在 $x$ 处可导；
- 但 $\sqrt{\cdot}$ 的导数在 $(0, 1)$ 上无界：对任意 $M : \mathbb{R}$，
  - 若 $M \ge 0$，取 $x = \bigl(\frac{1}{2(M+1)}\bigr)^2 \in (0, 1)$，则
    $\sqrt{\cdot}'(x) = M + 1 > M$；
  - 若 $M \le 0$，取 $x = \frac{1}{2}$，则 $\sqrt{\cdot}'(x) > 0 \ge M$。
-/

/-- 辅助引理：$\sqrt{\cdot}$ 的导数在开区间 $(0, 1)$ 上无界。 -/
private lemma sqrt_not_derivBoundedOn : ¬ DerivBoundedOn Real.sqrt 0 1 := by
  rintro ⟨M, hM⟩
  rcases le_total 0 M with hM0 | hM0
  · -- $M \ge 0$：取 $x = \bigl(\frac{1}{2(M+1)}\bigr)^2 \in (0, 1)$，此处导数为 $M + 1$。
    set x : ℝ := (1 / (2 * (M + 1))) ^ 2 with hxdef
    have hpos : 0 < 1 / (2 * (M + 1)) := by positivity
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := by
      have hle : 1 / (2 * (M + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hM0]
      nlinarith [sq_nonneg (1 / (2 * (M + 1)))]
    have hsqrt : Real.sqrt x = 1 / (2 * (M + 1)) := by
      rw [hxdef, Real.sqrt_sq (le_of_lt hpos)]
    have hderiv : deriv Real.sqrt x = 1 / (2 * Real.sqrt x) :=
      (Real.hasDerivAt_sqrt (ne_of_gt hx0)).deriv
    have hval : deriv Real.sqrt x = M + 1 := by
      rw [hderiv, hsqrt]
      field_simp
    have hbound := hM x ⟨hx0, hx1⟩
    rw [hval, abs_of_pos (by linarith : (0 : ℝ) < M + 1)] at hbound
    linarith
  · -- $M \le 0$：任意正的导数值都超过 $M$，取 $x = 1/2$ 即可。
    have hxmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hposd : 0 < deriv Real.sqrt (1 / 2) := by
      rw [(Real.hasDerivAt_sqrt (by norm_num : (1 / 2 : ℝ) ≠ 0)).deriv]
      positivity
    have hbound := hM (1 / 2) hxmem
    rw [abs_of_pos hposd] at hbound
    linarith

/-- 第 1-4 题（判断题，答案“错”）：取反例 $a = 0$、$b = 1$、
$f(x) = \sqrt{x}$，其导数在 $(0, 1)$ 上无界，故原全称断言不成立。 -/
theorem p1_4 : p1_4_stmt := by
  intro h
  have hcont : ContinuousOn Real.sqrt (Set.Icc (0 : ℝ) 1) :=
    Real.continuous_sqrt.continuousOn
  have hdiff : DifferentiableOn ℝ Real.sqrt (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).differentiableAt.differentiableWithinAt
  exact sqrt_not_derivBoundedOn (h 0 1 (by norm_num) Real.sqrt hcont hdiff)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_4
