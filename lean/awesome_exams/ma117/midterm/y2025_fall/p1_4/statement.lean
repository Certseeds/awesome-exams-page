module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 1-4 题（单选）

题面：设 $f(x) > 0$，$f'(x) < 0$，$f''(x) > 0$ 在 $[a, b]$ 上成立，记
$A_1 = \int_a^b f(x)\,dx$，$A_2 = f(b)(b - a)$，$A_3 = \frac{1}{2}(f(a) + f(b))(b - a)$，
则 (A) $A_1 < A_2 < A_3$，(B) $A_2 < A_1 < A_3$，(C) $A_3 < A_1 < A_2$，(D) $A_2 < A_3 < A_1$。

答案：B（$A_2 < A_1 < A_3$）。

建模与核验：
- 记号：$f'(x) < 0$ 写作 `deriv f x < 0`，$f''(x) > 0$ 写作 `0 < deriv (deriv f) x`。
- $A_2 < A_1$：由 `deriv f < 0` 与 `ContinuousOn f (Icc a b)` 得 `f` 在 $[a,b]$ 严格递减，
  故 $f(x) \ge f(b)$ 且在中点取严格不等号，配上连续性得严格积分不等式。
- $A_1 < A_3$：`strictConvexOn_of_deriv2_pos` 只需 `ContinuousOn f (Icc a b)` 与
  内部 `0 < deriv (deriv f)`（不要求 `deriv f` 单独连续），给出严格凸性；
  严格凸函数图形严格位于弦下方，再对弦函数作积分得 $A_1 < A_3$。
- 题面「$f''>0$ 在 $[a,b]$ 上成立」按通常约定理解为 `f` 在 `[a,b]` 连续、
  内部二阶可导且二阶导为正；命题采用这一最小前提。
-/

/-- 第 1-4 题：`A_2 = f b * (b - a) < A_1 = ∫_a^b f < A_3 = (f a + f b) / 2 * (b - a)`（选项 B）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn f (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, 0 < f x) →
    (∀ x ∈ Set.Ioo a b, deriv f x < 0) →
    (∀ x ∈ Set.Ioo a b, 0 < deriv (deriv f) x) →
    f b * (b - a) < (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) < (f a + f b) / 2 * (b - a)

end

end awesome_exams.ma117.midterm.y2025_fall.p1_4
