module

public import awesome_exams.ma127.midterm.y2024_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p4

@[expose] public section

/-!
# MA127 2024 春 期中 第四题

原题面（考点：曲率圆的方程）：Find an equation for the circle of
curvature of the graph of $y=\cos x$ at $x=0$.

答案：$x^2+y^2=1$。在 $x=0$ 处
$$f(0)=1,\qquad f'(0)=-\sin0=0,\qquad f''(0)=-\cos0=-1,$$
故曲率中心为
$$\left(0-\frac{0\cdot(1+0)}{-1},\ 1+\frac{1+0}{-1}\right)=(0,0),$$
曲率半径为
$$R=\frac{(1+0)^{3/2}}{|-1|}=1,$$
曲率圆方程为 $x^2+y^2=1$。

形式化约定：
- `y4`,`centerX4`,`centerY4`,`radius4` 见 `defs.lean`，
  其中 `centerX4`,`centerY4`,`radius4` 按曲线 $y=f(x)$ 的曲率中心与
  曲率半径公式定义；
- 命题断言 $f(0)=1$、$f'(0)=0$、$f''(0)=-1$，以及曲率中心为 $(0,0)$、
  曲率半径为 $1$（即曲率圆方程为 $x^2+y^2=1$）。
-/

/-- 第 4 题：$y=\cos x$ 在 $x=0$ 处的曲率圆圆心为 $(0,0)$、半径为 $1$，
即曲率圆方程为 $x^2+y^2=1$。 -/
abbrev p4_stmt : Prop :=
  y4 0 = 1 ∧ deriv y4 0 = 0 ∧ iteratedDeriv 2 y4 0 = -1 ∧
    centerX4 0 = 0 ∧ centerY4 0 = 0 ∧ radius4 0 = 1

end

end awesome_exams.ma127.midterm.y2024_spring.p4
