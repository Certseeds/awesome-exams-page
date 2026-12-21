module

public import awesome_exams.ma127.final.y2023_fall.p1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p1

open scoped Topology

@[expose] public section

/-!
# MA127 2023 秋 期末 第一题

题面：判断下列极限是否存在：
(A) $\lim\limits_{(x,y)\to(1,2)}\dfrac{\ln(1-x+xy)}{x-1}$；
(B) $\lim\limits_{(x,y)\to(0,0)}(x+y)^{x+y+xy}$。

独立核算（两问的极限均不存在）：

(A) 当 $y=2$ 时，$1-x+xy=1+x$，故
$$\frac{\ln(1-x+xy)}{x-1}=\frac{\ln(1+x)}{x-1}
  \sim \frac{\ln 2}{x-1}\qquad(x\to1).$$
当 $x\to1^+$ 时趋于 $+\infty$，当 $x\to1^-$ 时趋于 $-\infty$；
故不存在有限的二重极限（甚至不存在一个确定的无穷极限）。

(B) 在自然定义域 $x+y>0$ 内取两条趋于 $(0,0)$ 的路径：
- 取 $x=y=1/n$，则 $x+y=2/n$，$x+y+xy=2/n+1/n^2$，
  $$(x+y)^{x+y+xy}
   =\exp\!\left(\left(\frac2n+\frac1{n^2}\right)\ln\frac2n\right)\longrightarrow 1.$$
- 取 $x_n=1/\sqrt n$，$y_n=e^{-n}-1/\sqrt n$，则 $x_n+y_n=e^{-n}>0$，
  $x_n y_n=e^{-n}/\sqrt n-1/n$，从而
  $$(x_n+y_n+x_n y_n)\ln(x_n+y_n)
   =\bigl(e^{-n}(1+1/\sqrt n)-1/n\bigr)(-n)\longrightarrow 1,$$
  故沿此路径函数值趋于 $e$。
两条路径极限分别为 $1$ 与 $e\ne1$，故该极限不存在。
-/

/-- 1(A) 题：在自然定义域 $x\ne 1 \land 1-x+xy>0$ 上，极限
$\lim_{(x,y)\to(1,2)}\frac{\ln(1-x+xy)}{x-1}$ 不存在。 -/
abbrev p1_A_stmt : Prop :=
  ¬ ∃ L : ℝ, Filter.Tendsto fA1 (𝓝[domainA1] ((1 : ℝ), (2 : ℝ))) (𝓝 L)

/-- 1(B) 题：在自然定义域 $x+y>0$ 上，极限
$\lim_{(x,y)\to(0,0)}(x+y)^{x+y+xy}$ 不存在。 -/
abbrev p1_B_stmt : Prop :=
  ¬ ∃ L : ℝ, Filter.Tendsto fB1 (𝓝[domainB1] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

/-- 第一题：1(A) 与 1(B) 两小问的合取。 -/
abbrev p1_stmt : Prop :=
  p1_A_stmt ∧ p1_B_stmt

end

end awesome_exams.ma127.final.y2023_fall.p1
