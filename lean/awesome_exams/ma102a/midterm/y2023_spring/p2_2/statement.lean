module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p2_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2023 春 期中 第 2-2 题

题面：方程 $x^3 - 7xy + y^3 + 5 = 0$ 在点 $(1,1)$ 和 $(1,2)$ 近旁分别确定了函数
$y = f_1(x)$, $y = f_2(x)$。求 $f_1'(1)$ 和 $f_2'(1)$。

参考结果：$f_1'(1) = -1$，$f_2'(1) = \dfrac{11}{5}$。

形式化约定：
- 设 $F(x, y) = x^3 - 7xy + y^3 + 5$。隐函数 $g : \mathbb R \to \mathbb R$ 在 $1$ 的某邻域内
  满足方程（`∀ᶠ x in 𝓝 1, F (x, g x) = 0`），且满足分支初值 $g(1) = y_0$
  （第一支 $y_0 = 1$，第二支 $y_0 = 2$；注意 $F(1,1) = F(1,2) = 0$）。
- 隐函数存在性及可导性由隐函数定理保证（在 $(1,1)$ 处 $F_y = 3y^2 - 7x = -4 \ne 0$，
  在 $(1,2)$ 处 $F_y = 5 \ne 0$）。此处将局部可导性 `DifferentiableAt ℝ g 1` 作为前提给出，
  避免在命题中直接引用拓扑隐函数定理的复杂陈述；命题的核心是由局部恒等方程与初值
  推出 `HasDerivAt g (-1) 1` 与 `HasDerivAt g (11 / 5) 1`（非空真、非循环假设）。
-/

/-- 第 2-2 题：在 $(1,1)$ 与 $(1,2)$ 近旁由方程确定的隐函数在 $x=1$ 处的导数分别为
$-1$ 与 $\frac{11}{5}$。 -/
abbrev p2_2_stmt : Prop :=
  (∀ g : ℝ → ℝ,
      (∀ᶠ x in 𝓝 (1 : ℝ), x ^ 3 - 7 * x * g x + g x ^ 3 + 5 = 0) →
      g 1 = 1 → DifferentiableAt ℝ g 1 → HasDerivAt g (-1) 1) ∧
  (∀ g : ℝ → ℝ,
      (∀ᶠ x in 𝓝 (1 : ℝ), x ^ 3 - 7 * x * g x + g x ^ 3 + 5 = 0) →
      g 1 = 2 → DifferentiableAt ℝ g 1 → HasDerivAt g (11 / 5 : ℝ) 1)

end

end awesome_exams.ma102a.midterm.y2023_spring.p2_2
