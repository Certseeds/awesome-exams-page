module

public import awesome_exams.ma127.final.y2023_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_4

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-4

题面：若函数 $y=y(x)$ 的参数方程为
$x=2t+\ln^{2}t,\ y=(t+\ln t)^{2},\ t>0$，
则 $\left.\frac{d^{2}y}{dx^{2}}\right|_{t=1}=$
$\underline{\quad\quad\quad}$。

独立计算：
$x'(t)=2+\frac{2\ln t}{t}=\frac{2(t+\ln t)}{t}$，
$y'(t)=2(t+\ln t)\left(1+\frac1t\right)=
\frac{2(t+\ln t)(t+1)}{t}$，
故 $\frac{dy}{dx}=t+1$（$t$ 在 $1$ 附近）；
于是
$$\frac{d^2y}{dx^2}
 =\frac{\frac{d}{dt}(t+1)}{x'(t)}
 =\frac{t}{2(t+\ln t)},$$
在 $t=1$ 处为 $\frac12$。
-/

/-- 2-4 题：$\left.\frac{d^2y}{dx^2}\right|_{t=1}=\frac12$。 -/
abbrev p2_4_stmt : Prop :=
  d2yDx224 1 = 1 / 2

end

end awesome_exams.ma127.final.y2023_spring.p2_4
