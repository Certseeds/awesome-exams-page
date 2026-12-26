module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_2

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 2-2 题（填空）

题面：$f(x) = (1 - x)^{-5}(x + 1)^{1/2}$ 在 $x = 0$ 处的线性化（linearization）为
$L(x) = $ ______。

答案：$L(x) = 1 + \frac{11}{2} x$。

建模与核验：
- $f(0) = (1)^{-5} \cdot 1^{1/2} = 1$。
- $f'(x) = 5(1 - x)^{-6} \sqrt{x + 1} + (1 - x)^{-5} \frac{1}{2\sqrt{x+1}}$，
  故 $f'(0) = 5 + 1/2 = 11/2$。
- 线性化 $L(x) = f(0) + f'(0)\,x = 1 + \frac{11}{2} x$。
-/

/-- 第 2-2 题给定的函数 `f(x) = (1 - x)^(-5) * √(x + 1)`。 -/
noncomputable def f22 (x : ℝ) : ℝ :=
  (1 / (1 - x) ^ 5) * Real.sqrt (x + 1)

/-- 第 2-2 题：`f22 0 = 1`、`f22` 在 `0` 处导数为 `11/2`，故线性化为 `1 + (11/2) x`。 -/
abbrev p2_2_stmt : Prop :=
  f22 0 = 1 ∧ HasDerivAt f22 (11 / 2) 0 ∧
    ∀ x : ℝ, f22 0 + deriv f22 0 * x = 1 + (11 / 2) * x

end

end awesome_exams.ma117.midterm.y2025_fall.p2_2
