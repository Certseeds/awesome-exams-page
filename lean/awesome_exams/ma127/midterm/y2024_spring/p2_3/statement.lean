module

public import awesome_exams.ma127.midterm.y2024_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_3

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-3

原题面：如果 $x=t^3+4t,\ y=t^2-3t$，那么
$\left.\dfrac{d^2y}{dx^2}\right|_{t=0}=\underline{\quad\quad\quad}$。

答案：$\dfrac18$。$x'(t)=3t^2+4$、$y'(t)=2t-3$，
$\frac{dy}{dx}=\frac{2t-3}{3t^2+4}$，
$$\frac{d^2y}{dx^2}
 =\frac{1}{3t^2+4}\cdot
  \frac{2(3t^2+4)-(2t-3)(6t)}{(3t^2+4)^2}
 =\frac{-6t^2+18t+8}{(3t^2+4)^3},$$
故在 $t=0$ 处为 $\frac{8}{64}=\frac18$。

形式化约定：
- `x23`,`y23`,`dydx23`,`d2y23` 见 `defs.lean`；
- 命题断言 `d2y23 0 = 1/8`，其中 `d2y23` 按链式法则
  $\frac{d^2y}{dx^2}=\frac{1}{x'(t)}
    \frac{d}{dt}\left(\frac{y'(t)}{x'(t)}\right)$
  定义。
-/

/-- 第 2-3 题：$\left.\dfrac{d^2y}{dx^2}\right|_{t=0}=\dfrac18$。 -/
abbrev p2_3_stmt : Prop :=
  d2y23 0 = 1 / 8

end

end awesome_exams.ma127.midterm.y2024_spring.p2_3
