module

public import awesome_exams.ma127.final.y2024_spring.p4.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LocalExtr

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p4

@[expose] public section

/-!
# MA127 2024 春 期末 第四题

题面：求函数 $f(x,y)=x^2+y^2+xy^2+2$ 的所有局部极值。

独立核算：驻点满足
$$f_x=2x+y^2=0,\qquad f_y=2y+2xy=2y(1+x)=0.$$
由 $f_y=0$ 得 $y=0$ 或 $x=-1$：$y=0$ 时 $x=0$，得 $(0,0)$；
$x=-1$ 时 $y^2=2$，得 $(-1,\sqrt2)$、$(-1,-\sqrt2)$。
二阶偏导为
$$f_{xx}=2,\qquad f_{yy}=2+2x,\qquad f_{xy}=2y,$$
判别式
$$D=f_{xx}f_{yy}-f_{xy}^2=4(1+x-y^2).$$
在 $(0,0)$：$D=4>0$ 且 $f_{xx}=2>0$，为严格局部极小值点，
极小值 $f(0,0)=2$。
在 $(-1,\pm\sqrt2)$：$D=-8<0$，为鞍点，不是极值点
（沿 $x=-1$ 有 $f(-1,y)=3$ 恒定，进一步验证非严格极值）。
故唯一的局部极值为极小值 $2$（在 $(0,0)$ 取得），无局部极大值。
-/

/-- 第四题：$f$ 唯一的局部极小值点为 $(0,0)$（极小值 $2$），
且无局部极大值。 -/
abbrev p4_stmt : Prop :=
  (∀ p : ℝ × ℝ, IsLocalMin f4 p ↔ p = ((0 : ℝ), (0 : ℝ))) ∧
    (∀ p : ℝ × ℝ, ¬ IsLocalMax f4 p) ∧
      f4 ((0 : ℝ), (0 : ℝ)) = 2

end

end awesome_exams.ma127.final.y2024_spring.p4
