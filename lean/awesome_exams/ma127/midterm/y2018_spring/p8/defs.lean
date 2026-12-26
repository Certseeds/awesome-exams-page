module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p8

@[expose] public section

/-!
# MA127 2018 春 期中 第八题（临界点与二阶导数判别）的给定对象

题面函数
$$f(x,y)=x^4+y^4+4xy.$$
其偏导为 $f_x=4x^3+4y$、$f_y=4y^3+4x$；令其为零得
$(x,y)\in\{(0,0),(1,-1),(-1,1)\}$。
二阶偏导 $f_{xx}=12x^2$、$f_{yy}=12y^2$、$f_{xy}=4$，
Hessian 行列式 $H=144x^2y^2-16$：
- $(0,0)$：$H=-16<0$，鞍点；
- $(1,-1)$ 与 $(-1,1)$：$H=128>0$ 且 $f_{xx}=12>0$，局部极小点。
-/

/-- 第 8 题函数 $f(x,y)=x^4+y^4+4xy$（自变量视为乘积点 $(x,y)$）。 -/
noncomputable def f8 (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 4 + p.2 ^ 4 + 4 * p.1 * p.2

end

end awesome_exams.ma127.midterm.y2018_spring.p8
