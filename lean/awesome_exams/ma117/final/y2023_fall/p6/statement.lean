module

public import awesome_exams.ma117.final.y2023_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 第六题（两个极限）

原题面：求下列极限
- 6-1：$\displaystyle\lim_{x\to0}\frac{e^x-1-x}{x^2}$；
- 6-2：$\displaystyle\lim_{x\to+\infty}\left(x-x^2\ln\left(1+\frac1x\right)\right)$。

答案：两题极限均为 $\dfrac12$。

计算：
- 6-1：由泰勒展开 $e^x=1+x+\dfrac{x^2}{2}+o(x^2)$（$x\to0$），
  得 $e^x-1-x\sim\dfrac{x^2}{2}$，故极限为 $\dfrac12$。
  （也可两次使用洛必达法则。）
- 6-2：由 $\ln(1+t)=t-\dfrac{t^2}{2}+\dfrac{t^3}{3}+o(t^3)$
  （$t\to0$），取 $t=1/x$（$x\to+\infty$）得
  $$x^2\ln\left(1+\frac1x\right)
    =x^2\left(\frac1x-\frac1{2x^2}+\frac1{3x^3}+o(x^{-3})\right)
    =x-\frac12+\frac1{3x}+o(x^{-1}),$$
  故 $x-x^2\ln(1+1/x)\to\dfrac12$。

形式化约定：
- 两个被求极限表达式定义在 `defs.lean` 的 `expr6_1`、`expr6_2` 中；
- 6-1 因分母 $x^2$ 在 $x=0$ 为零，取去心邻域 `𝓝[≠] 0`；
- 6-2 取 $x\to+\infty$ 的 `atTop`；
- `p6_1_stmt`、`p6_2_stmt` 分别断言极限值为 $1/2$，
  `p6_stmt` 为二者合取。
-/

/-- 第 6-1 题：$\displaystyle\lim_{x\to0}\frac{e^x-1-x}{x^2}=\frac12$。 -/
abbrev p6_1_stmt : Prop :=
  Tendsto expr6_1 (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ))

/-- 第 6-2 题：
$\displaystyle\lim_{x\to+\infty}\left(x-x^2\ln\left(1+\frac1x\right)\right)
=\frac12$。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto expr6_2 atTop (𝓝 (1 / 2 : ℝ))

/-- 第六题：两个极限的值均为 $1/2$。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma117.final.y2023_fall.p6
