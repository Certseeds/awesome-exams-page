module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p6

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2018 春 期中 第六题（二重极限）

原题面：求 $\displaystyle\lim_{(x,y)\to(0,0)}
  \dfrac{x^2y}{x^2+y^2}$，若存在求出该值，否则说明理由。

数学事实：对题面函数 $f(x,y)=\dfrac{x^2y}{x^2+y^2}$（原点补 0），有
$$|f(x,y)|\le \frac{x^2|y|}{x^2}=|y|\to 0,$$
故极限存在且等于 $0$。

**原参考答案有误**：答案写“极限不存在”，其路径计算
$$\frac{x^2(kx^2)}{x^4+k^2x^4}=\frac{k}{1+k^2}$$
实际上是用错了分母（算的是 $\dfrac{x^2y}{x^4+y^2}$；按题面分母
$x^2+y^2$，该路径上 $f(x,kx^2)=\dfrac{kx^2}{1+k^2x^2}\to0$）。
注：对“预期函数” $\dfrac{x^2y}{x^4+y^2}$ 沿 $y=0$ 得 $0$、沿 $y=x^2$ 得
$\tfrac12$，确实极限不存在；但题面分母为 $x^2+y^2$，故按题面以
`Tendsto ... (𝓝 0)` 建模，并在注释中说明原答案笔误。
-/

/-- 第 6 题：$\lim_{(x,y)\to(0,0)}\dfrac{x^2y}{x^2+y^2}=0$
（原答案“不存在”系分母误用，见上方模块注释）。 -/
abbrev p6_stmt : Prop :=
  Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
    (𝓝[≠] (0, 0)) (𝓝 0)

end

end awesome_exams.ma127.midterm.y2018_spring.p6
