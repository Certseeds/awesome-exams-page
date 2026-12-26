module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_2

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 2-2 题

题面：`f(x) = ∛(1 + 5 x^4)` 在 `x = 0` 处的线性化 `L(x) =` ____。

答案：`L(x) = 1`（`f(0) = 1`，`f'(0) = 0`）。

建模要点：Mathlib 中无 `Real.cbrt`，这里直接用实数幂 `(1 + 5 x^4) ^ (1/3)`；
由于 `1 + 5 x^4 ≥ 1 > 0` 对一切实数 `x` 成立，
`Real.rpow` 与实立方根一致，无需自建分段立方根函数
（第 6 题因出现负底数才自建 `cbrtR`）。
线性化定义为 `L(x) = f(0) + f'(0) (x - 0)`，命题断言其为常数 `1`。
-/

/-- 第 2-2 题中的函数 `f22(x) = (1 + 5 x^4)^{1/3}`。 -/
noncomputable def f22 (x : ℝ) : ℝ :=
  (1 + 5 * x ^ 4) ^ ((1 : ℝ) / 3)

/-- 第 2-2 题：`f22` 在 `0` 处的线性化为 `L(x) = 1`。 -/
abbrev p2_2_stmt : Prop :=
  f22 0 = 1 ∧
  HasDerivAt f22 0 0 ∧
  (∀ x : ℝ, f22 0 + deriv f22 0 * x = 1)

end

end awesome_exams.ma117.midterm.y2024_fall.p2_2
