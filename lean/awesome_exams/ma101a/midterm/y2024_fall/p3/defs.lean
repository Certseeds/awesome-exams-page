module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p3

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 3 题（分段函数及其导函数）的给定对象

原题面（三、（本题满分 15 分））：

> 考虑函数
> $$
> f(x) =
> \begin{cases}
> x^2 \sin \frac{1}{x}, & x \neq 0 \\
> 0, & x = 0
> \end{cases}
> $$
> 3-1 求 $f'(0)$ 的值
> 3-2 证明：导函数 $f'(x)$ 在 $x = 0$ 处不连续

编码约定与陷阱说明：
- 分段函数按题面逐字用 `if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)` 编码：
  第二分支即 $x^2\sin\frac1x$，其中正弦为 `Real.sin`，平方为 `x ^ 2`。
- 关于 $x = 0$ 处的分支：Lean 的实数除法是全函数，按约定 `1 / 0 = 0`，
  因而第二分支在 $x = 0$ 处也会取值 `0 ^ 2 * Real.sin 0 = 0`；但为了忠实原题面
  的分段定义并将 $x = 0$ 的处理留在显式条件分支中，这里仍显式写出 `if x = 0 then 0 …`，
  不依赖除法零约定来「自动」得到 $f(0) = 0$。
- 对 $x \ne 0$，`1 / x` 与题面 $\frac{1}{x}$ 一致；`Real.sin` 的自变量单位为弧度，
  与数学分析惯例一致。
- `noncomputable` 是因为 `Real.sin` 与实数除法不作可计算解释；定义本身在 Lean 中
  仍有完整的一阶逻辑含义，可直接用于 `deriv`、`HasDerivAt`、`ContinuousAt` 等命题。
- 本文件只给出函数 `f` 本身；关于 $f'(0)$ 与导函数连续性的命题见 `statement.lean`。
-/

/-- 第 3 题题面给出的分段函数
$$f(x) = \begin{cases} x^2\sin\frac1x, & x \ne 0, \\ 0, & x = 0. \end{cases}$$

在 Lean 中编码为 `if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)`；
`x = 0` 分支显式给出 `0`，与题面第二行一致。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

end

end awesome_exams.ma101a.midterm.y2024_fall.p3
