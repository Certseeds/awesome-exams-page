module

public import awesome_exams.ma127.midterm.y2023_spring.p2_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_3

@[expose] public section

/-!
# MA127 2023 春 期中 填空题 2-3

原题面：一质点以加速度 $a(t)=\langle e^t,t,\sin 2t\rangle$ 运动，
在 $t=0$ 时位于原点且初速度 $v(0)=\langle1,0,0\rangle$。
求其位置函数。

答案：
$$v(t)=\left(e^t,\ \frac{t^2}{2},\ \frac{1-\cos 2t}{2}\right),\qquad
  r(t)=\left(e^t-1,\ \frac{t^3}{6},\ \frac t2-\frac{\sin 2t}{4}\right).$$
由 $v(t)=\int_0^t a(s)\,ds+v(0)$ 与 $r(t)=\int_0^t v(s)\,ds+r(0)$
即得。

形式化约定：
- `a23`,`v23`,`r23` 见 `defs.lean`；
- 命题断言初值条件 $r(0)=0$、$v(0)=(1,0,0)$，以及对一切 $t$
  `HasDerivAt v23 (a23 t) t` 与 `HasDerivAt r23 (v23 t) t`；
  这组初值条件与微分方程唯一确定题面所求位置函数。
-/

/-- 第 2-3 题：位置函数 $r(t)$ 满足初值条件及
$v'=a$、$r'=v$，即
$r(t)=(e^t-1,\ t^3/6,\ t/2-\sin(2t)/4)$。 -/
abbrev p2_3_stmt : Prop :=
  r23 0 = ![0, 0, 0] ∧
    v23 0 = ![1, 0, 0] ∧
    (∀ t : ℝ, HasDerivAt v23 (a23 t) t) ∧
    (∀ t : ℝ, HasDerivAt r23 (v23 t) t)

end

end awesome_exams.ma127.midterm.y2023_spring.p2_3
