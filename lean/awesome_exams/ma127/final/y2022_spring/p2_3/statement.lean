module

public import awesome_exams.ma127.final.y2022_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_3

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-3

题面：若区域 $D=\{(x,y)\mid x^2+y^2\le1\}$，则
$\iint_D e^{-x^2-y^2}\,dx\,dy=\underline{\quad}$。

化为极坐标：
$\int_0^{2\pi}\int_0^1 e^{-r^2}r\,dr\,d\theta
 =\pi(1-e^{-1})$。
-/

/-- 2-3 题：该二重积分为 $\pi(1-e^{-1})$。 -/
abbrev p2_3_stmt : Prop :=
  integral23 = Real.pi * (1 - Real.exp (-1 : ℝ))

end

end awesome_exams.ma127.final.y2022_spring.p2_3
