module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-8

原题面：设区域 $D$ 由直线 $x=2,\ y=2$ 以及坐标轴围成，
二维随机变量 $(X,Y)$ 在区域 $D$ 上服从均匀分布。
则 $X$ 的边缘概率密度函数在 $x=1$ 处的值为
$\underline{\quad\quad\quad}$。

答案：$\frac12$。区域 $D=[0,2]^2$ 面积为 $4$，均匀分布的联合密度为
$f(x,y)=\frac14$（$0\le x,y\le2$）。固定 $x=1$，
$$f_X(1)=\int_0^2\frac14\,dy=\frac12.$$
-/

/-- 填空题 2-8：均匀分布在 $[0,2]^2$ 上的 $(X,Y)$，其
$f_X(1)=1/2$。 -/
abbrev p2_8_stmt : Prop :=
  IsProbabilityMeasure squareMeasure28 ∧ marginalDensityX28 1 = 1 / 2

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_8
