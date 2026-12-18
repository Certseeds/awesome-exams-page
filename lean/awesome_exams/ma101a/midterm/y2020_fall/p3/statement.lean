module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p3

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 3 题（证明题：对数不等式）

原题面：设 $0<x<1$，证明
$$2x<\ln\frac{1+x}{1-x}<\frac{2x}{1-x^{2}}.$$

形式化约定：
- `Real.log` 是实数的自然对数 $\ln$；
- 量词与定义域严格按题面：对任意实数 `x`，在 `0 < x` 且 `x < 1` 的前提下，
  中项 `Real.log ((1 + x) / (1 - x))` 的两侧严格不等式同时成立；
- 当 $0<x<1$ 时 `1 + x > 0`、`1 - x > 0`，故 `(1 + x) / (1 - x) > 0`，`Real.log`
  在通常的数学意义下取值；同时 `1 - x ^ 2 > 0`，右端分母非零。
-/

/-- 第 3 题命题：对任意 $x \in (0, 1)$，
$$2x < \ln\frac{1+x}{1-x} < \frac{2x}{1-x^{2}}.$$
即 `2 * x < Real.log ((1 + x) / (1 - x))` 与
`Real.log ((1 + x) / (1 - x)) < 2 * x / (1 - x ^ 2)` 同时成立。 -/
abbrev p3_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    2 * x < Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) < 2 * x / (1 - x ^ 2)

end

end awesome_exams.ma101a.midterm.y2020_fall.p3
