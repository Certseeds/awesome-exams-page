module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p6

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2024 春 期中 第六题

原题面：计算极限（禁止使用洛必达法则）。
- 6-1：$\displaystyle\lim_{x\to\infty}
  \left(\frac{1}{e^{1/x}-1}-x\right)$；
- 6-2：$\displaystyle\lim_{x\to0}
  \frac{e^{x^2+x}-e^x+2\ln(\cos x)}{x^3}$。

答案：
- 6-1：$-\dfrac12$。令 $u=1/x\to0$，则
  $$\frac{1}{e^u-1}-\frac1u
    =\frac{u-(e^u-1)}{u(e^u-1)}\longrightarrow-\frac12;$$
- 6-2：$1$。由展开
  $$e^{x+x^2}=1+x+\frac32x^2+\frac76x^3+O(x^4),\qquad
    e^x=1+x+\frac12x^2+\frac16x^3+O(x^4),$$
  $$2\ln(\cos x)=2\left(-\frac{x^2}{2}+O(x^4)\right)=-x^2+O(x^4),$$
  故分子为 $x^3+O(x^4)$，除以 $x^3$ 后极限为 $1$。

形式化约定：
- 6-1 用 `Tendsto ... atTop (𝓝 (-1/2))` 表示 $x\to+\infty$ 时的极限；
- 6-2 用 `Tendsto ... (𝓝[≠] 0) (𝓝 1)` 表示 $x\to0$（$x\ne0$）时的极限；
- 题面限制“禁止使用洛必达法则”无法在命题中编码，模块注释保留该要求。
-/

/-- 第 6-1 题：$\displaystyle\lim_{x\to\infty}
\left(\frac{1}{e^{1/x}-1}-x\right)=-\dfrac12$。 -/
abbrev p6_1_stmt : Prop :=
  Tendsto (fun x : ℝ => 1 / (Real.exp (1 / x) - 1) - x) atTop
    (𝓝 ((-1 : ℝ) / 2))

/-- 第 6-2 题：$\displaystyle\lim_{x\to0}
\frac{e^{x^2+x}-e^x+2\ln(\cos x)}{x^3}=1$。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (Real.exp (x ^ 2 + x) - Real.exp x + 2 * Real.log (Real.cos x)) / x ^ 3)
    (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ))

end

end awesome_exams.ma127.midterm.y2024_spring.p6
