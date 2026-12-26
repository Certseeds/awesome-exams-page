module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_5

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 1-5 题（单选）

题面：设 $f(x)$ 在 $x = a$ 可导，而 $|f(x)|$ 在 $x = a$ 不可导，则
(A) $f(a) = 0,\ f'(a) = 0$；(B) $f(a) = 0,\ f'(a) \ne 0$；
(C) $f(a) \ne 0,\ f'(a) = 0$；(D) $f(a) \ne 0,\ f'(a) \ne 0$。

答案：B（$f(a) = 0$ 且 $f'(a) \ne 0$）。

建模与核验：
- 若 $f(a) \ne 0$，由连续性在 $a$ 的邻域内 $f$ 保号，$|f| = \pm f$ 在该邻域内与 $f$
  重合，因而在 $a$ 可导，矛盾；故 $f(a) = 0$。
- 若还有 $f'(a) = 0$，则 $|f(x)| - |f(a)| = |f(x) - f(a)| = o(|x - a|)$，
  从而 $|f|$ 在 $a$ 可导（导数为 $0$），矛盾；故 $f'(a) \ne 0$。
-/

/-- 第 1-5 题：`f` 在 `a` 可导而 `|f|` 在 `a` 不可导，蕴含 `f a = 0` 且 `deriv f a ≠ 0`（选项 B）。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ), DifferentiableAt ℝ f a →
    ¬ DifferentiableAt ℝ (fun x => |f x|) a → f a = 0 ∧ deriv f a ≠ 0

end

end awesome_exams.ma117.midterm.y2025_fall.p1_5
