module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p1

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 1 题（计算题 1-1~1-6）的给定对象

原题面（一、计算题，要求写出详细的计算过程，每小题 6 分，共 36 分）中的三个待求导函数：

- 1-2：$y = \ln (x + \frac{1}{x})$；
- 1-3：$f(x) = |\sin x|^3$；
- 1-5：$f(x) = \frac{e^x \arctan x}{x}$。

编码约定：
- 自然对数用 `Real.log`，指数用 `Real.exp`，反正切用 `Real.arctan`，
  正弦、余弦用 `Real.sin`、`Real.cos`，绝对值用 `|·|`。
- 1-2 的 `Real.log` 按 Mathlib 约定对负数取 $\ln |x|$（$x=0$ 时为 `0`）；
  原题中 $\ln(x+\frac1x)$ 的实定义域为 $x>0$，而命题 `p1_2_stmt` 按任务约定
  对所有 $x\ne0$ 陈述（见 `statement.lean` 的说明）。
- 1-3 严格按题面 $|\sin x|^3$ 编码为 `|Real.sin x| ^ 3`。
- 1-5 中 $\frac{e^x\arctan x}{x}$ 按 Lean 的除法约定了 `x = 0` 处取 `0`，
  但 `p1_5_stmt` 只在 $x\ne0$ 上陈述。
-/

/-- 1-2 中的函数 $y = \ln(x + \frac{1}{x})$（原题定义域 $x>0$；
表达式对 $x\ne0$ 有定义，其中 `Real.log` 在负数处取 $\ln|\cdot|$）。 -/
noncomputable def f1_2 (x : ℝ) : ℝ := Real.log (x + 1 / x)

/-- 1-3 中的函数 $f(x) = |\sin x|^3$。 -/
noncomputable def f1_3 (x : ℝ) : ℝ := |Real.sin x| ^ 3

/-- 1-5 中的函数 $f(x) = \frac{e^x \arctan x}{x}$（原题定义域 $x\ne0$；
Lean 的除法在 $x=0$ 处取 `0`，不影响 $x\ne0$ 上的命题）。 -/
noncomputable def f1_5 (x : ℝ) : ℝ := Real.exp x * Real.arctan x / x

end

end awesome_exams.ma101a.midterm.y2024_fall.p1
