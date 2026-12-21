module

public import awesome_exams.ma127.final.y2023_spring.p3.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LocalExtr

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p3

@[expose] public section

/-!
# MA127 2023 春 期末 第三题

题面：求函数 $f(x,y)=x^{3}+2y^{2}-3x-12y$ 的所有极值。

独立计算：驻点满足
$f_x=3x^2-3=0$、$f_y=4y-12=0$，得 $(1,3)$ 与 $(-1,3)$。
$f_{xx}=6x,\ f_{yy}=4,\ f_{xy}=0$。
在 $(1,3)$ 处 $f_{xx}f_{yy}-f_{xy}^2=24>0$ 且 $f_{xx}=6>0$，
为严格局部极小值点，$f(1,3)=1+18-3-36=-20$。
在 $(-1,3)$ 处判别式 $-24<0$，为鞍点，不是极值点。
故函数唯一的极值为极小值 $-20$（在 $(1,3)$ 取得），无极大值。
-/

/-- 第三题：$f$ 唯一的局部极小值点为 $(1,3)$（极小值 $-20$），且无局部极大值。 -/
abbrev p3_stmt : Prop :=
  (∀ p : ℝ × ℝ, IsLocalMin f3 p ↔ p = ((1 : ℝ), (3 : ℝ))) ∧
    (∀ p : ℝ × ℝ, ¬ IsLocalMax f3 p) ∧
      f3 ((1 : ℝ), (3 : ℝ)) = -20

end

end awesome_exams.ma127.final.y2023_spring.p3
