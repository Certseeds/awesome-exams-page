module

public import awesome_exams.ma127.final.y2025_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_2

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-2

题面：设 $D$ 为区域 $\{(x,y)\mid x^2+y^2\le1\}$，则
$\iint_D(x^2+y^2)\,dx\,dy=\underline{\quad\quad\quad}$。

独立核算：取极坐标 $x=r\cos\theta,\ y=r\sin\theta$，
$x^2+y^2=r^2$，$dx\,dy=r\,dr\,d\theta$，故
$$\iint_D(x^2+y^2)\,dx\,dy
 =\int_0^{2\pi}\!\!\int_0^1 r^2\cdot r\,dr\,d\theta
 =2\pi\cdot\frac14=\frac{\pi}{2}.$$
-/

/-- 2-2 题：该二重积分等于 $\frac{\pi}{2}$。 -/
abbrev p2_2_stmt : Prop :=
  integral22 = Real.pi / 2

end

end awesome_exams.ma127.final.y2025_spring.p2_2
