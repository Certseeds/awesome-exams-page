module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p2

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 2 题（计算题：求导）—— 定义

本文件给出第 2 题（2-1、2-2、2-3）中三个待求导函数的定义：

- 2-1：$y = \log_x 2$（$x > 0$，$x \ne 1$）；
- 2-2：$y = x^2$（题面附注 $x > 0$）；
- 2-3：$y = |\sin x|^3$。

其中 $\log_x 2$ 采用数学分析中的通常约定：以 $x$ 为底 $2$ 的对数等于
$\frac{\ln 2}{\ln x}$，这里 `Real.log` 是实数的自然对数。
-/

/-- 第 2-1 题给定的函数 $y = \log_x 2$（$x > 0$，$x \ne 1$）。

按数学分析约定，$\log_x 2 = \frac{\ln 2}{\ln x}$，其中 `Real.log` 是自然对数。
本定义对全体实数 `x` 给出表达式；命题 `p2_1_stmt` 只在 $x > 0$、$x \ne 1$ 上使用它。
（当 $x \le 0$ 时 `Real.log x` 按 Mathlib 的延拓等于 $\ln|x|$（$x=0$ 时为 `0`），
当 `x = 1` 时 `Real.log x = 0`；由 Lean 除法约定 `a / 0 = 0`，这些点处表达式的取值
没有数学意义，它们也不在命题的量化范围内。） -/
noncomputable def f2_1 (x : ℝ) : ℝ := Real.log 2 / Real.log x

/-- 第 2-2 题给定的函数 $y = x^2$。

按题面字面取 $y = x^2$；题面附注的 $x > 0$ 对求导结论而言冗余，但 `p2_2_stmt`
仍保留该定义域条件（详见 `p2_2_stmt` 的说明）。 -/
noncomputable def f2_2 (x : ℝ) : ℝ := x ^ 2

/-- 第 2-3 题给定的函数 $y = |\sin x|^3$。 -/
noncomputable def f2_3 (x : ℝ) : ℝ := |Real.sin x| ^ 3

end

end awesome_exams.ma101a.midterm.y2020_fall.p2
