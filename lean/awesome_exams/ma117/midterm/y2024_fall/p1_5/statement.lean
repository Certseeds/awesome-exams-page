module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_5

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 1-5 题

题面：下列哪项一定正确？
(A) 若 `f` 在 `a` 可导，则 `|f|` 在 `a` 可导；
(B) 若 `|f|` 在 `a` 可导，则 `f` 在 `a` 可导；
(C) 若 `f` 在 `a` 可导且 `f(a) = 0, f'(a) = 0`，则 `|f|` 在 `a` 可导；
(D) 若 `f` 在 `a` 可导且 `f(a) = 0, f'(a) ≠ 0`，则 `|f|` 在 `a` 可导。

答案：(C)。

建模要点：
- (C) 对一切 `f, a` 成立：`f(a) = 0` 且 `f'(a) = 0` 时，
  `f(x) - f(a) = o(x - a)`，故 `|f(x)| = o(x - a)`，
  `|f|` 在 `a` 可导且导数为 `0`；用 `HasDerivAt (fun x => |f x|) 0 a` 陈述。
- (A)、(D) 都用反例 `f(x) = x, a = 0`：`f` 在 `0` 可导
  （`f(0) = 0, f'(0) = 1 ≠ 0`），但 `|x|` 在 `0` 不可导
  （Mathlib：`not_differentiableAt_abs_zero`）。
- (B) 的反例取阶跃函数 `f15 x = if x < 0 then -1 else 1`：
  `|f15| ≡ 1` 在 `0` 可导，而 `f15` 在 `0` 不连续，故不可导。
-/

/-- 第 1-5 题 (B) 的反例：在 `0` 处跳跃的阶跃函数（`x < 0` 时为 `-1`，否则为 `1`）。 -/
noncomputable def f15 (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

/-- 第 1-5 题：(C) 普遍成立，而 (A)、(B)、(D) 均有反例。 -/
abbrev p1_5_stmt : Prop :=
  (∀ (f : ℝ → ℝ) (a : ℝ),
    HasDerivAt f 0 a → f a = 0 → HasDerivAt (fun x : ℝ => |f x|) 0 a) ∧
  (HasDerivAt (fun x : ℝ => x) 1 0 ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0) ∧
  (HasDerivAt (fun x : ℝ => x) 1 0 ∧ (fun x : ℝ => x) 0 = 0 ∧ (1 : ℝ) ≠ 0 ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0) ∧
  (∀ x : ℝ, |f15 x| = 1) ∧
  DifferentiableAt ℝ (fun x : ℝ => |f15 x|) 0 ∧
  ¬ DifferentiableAt ℝ f15 0

end

end awesome_exams.ma117.midterm.y2024_fall.p1_5
