module

public import awesome_exams.ma127.final.y2019_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_4

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-4

原题面：对函数 $f(x,y)=2x^4+y^4-2x^2-2y^2$ 的驻点，下列哪个命题正确？
- (A) $(0,0)$ 是局部极小值点；
- (B) $(0,1)$ 是局部极大值点；
- (C) $(0,-1)$ 是鞍点；
- (D) 所有驻点中没有局部极大值点。

答案：**(C)**。

分析：$f_x=8x^3-4x=4x(2x^2-1)$，$f_y=4y^3-4y=4y(y^2-1)$；
$f_{xx}=24x^2-4$，$f_{yy}=12y^2-4$，$f_{xy}=0$。
在 $(0,0)$：$f_{xx}=f_{yy}=-4$，$f_{xx}f_{yy}>0$，为局部极大值（故 A、D 错）；
在 $(0,1)$：$f_{xx}f_{yy}=-4\cdot8<0$，为鞍点（故 B 错）；
在 $(0,-1)$：$f_{xx}=-4,\ f_{yy}=8$，$f_{xx}f_{yy}<0$，为鞍点，故 C 正确。
（事实上沿 $x$ 方向 $f(x,-1)=-1+2x^4-2x^2<-1$，沿 $y$ 方向
$f(0,-1+\varepsilon)=-1+4\varepsilon^2-4\varepsilon^3+\varepsilon^4>-1$
对充分小 $\varepsilon\ne0$ 成立。）

形式化约定：
- 函数 `f2_4` 与鞍点谓词 `IsSaddlePoint` 定义在 `defs.lean`；
  鞍点按“驻点且既非局部极小也非局部极大”定义；
- 命题断言正确选项 (C)（$(0,-1)$ 是鞍点），同时排除干扰项：
  (A) $(0,0)$ 是局部极大而非局部极小；
  (B) $(0,1)$ 是鞍点（非局部极大）；
  (D) 存在局部极大值驻点（如 $(0,0)$）。
-/

/-- 第 2-4 题（正确选项 C，并排除 A/B/D）：$(0,-1)$ 是鞍点；$(0,0)$ 是局部极大而非局部极小；
$(0,1)$ 是鞍点；存在局部极大值驻点。 -/
abbrev p2_4_stmt : Prop :=
  IsSaddlePoint f2_4 ((0 : ℝ), (-1 : ℝ)) ∧
  (IsLocalMax f2_4 ((0 : ℝ), (0 : ℝ)) ∧ ¬ IsLocalMin f2_4 ((0 : ℝ), (0 : ℝ))) ∧
  IsSaddlePoint f2_4 ((0 : ℝ), (1 : ℝ)) ∧
  (∃ p : ℝ × ℝ, fderiv ℝ f2_4 p = 0 ∧ IsLocalMax f2_4 p)

end

end awesome_exams.ma127.final.y2019_spring.p2_4
