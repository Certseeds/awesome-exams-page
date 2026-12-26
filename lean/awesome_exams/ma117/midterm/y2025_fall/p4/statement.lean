module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p4

@[expose] public section

/-!
# 2025 秋 MA117 期中 第四大题

题面：求函数 $f(x) = x^2 |x^3 - x|$ 在 $\mathbb{R}$ 上的全部不可导点。

答案：不可导点集为 $\{-1, 1\}$。

建模与核验：
- $f(x) = x^2 |x| |x^2 - 1|$。在 $x \notin \{0, \pm 1\}$ 附近 $f$ 是多项式（带固定符号的绝对值），
  故可导。
- 在 $x = 0$：$f(x)/x = x |x| (1 - x^2) \to 0$（$|x^2 - 1| = 1 - x^2$ 当 $|x| < 1$），
  故 $f$ 在 $0$ 可导且 $f'(0) = 0$。
- 在 $x = 1$：去心差商 $f(x)/(x - 1)$ 左侧极限为 $-2$、右侧极限为 $2$，不可导。
- 在 $x = -1$：$f(x)$ 关于 $x = -1$ 的左右差商极限分别为 $2$ 与 $-2$，不可导。
-/

/-- 第四大题给定的函数 `f(x) = x^2 * |x^3 - x|`。 -/
noncomputable def f4 (x : ℝ) : ℝ :=
  x ^ 2 * |x ^ 3 - x|

/-- 第四大题：`f4` 的不可导点集恰为 `{-1, 1}`。 -/
abbrev p4_stmt : Prop :=
  {x : ℝ | ¬ DifferentiableAt ℝ f4 x} = {-1, 1}

end

end awesome_exams.ma117.midterm.y2025_fall.p4
