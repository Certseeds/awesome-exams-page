module

public import awesome_exams.ma127.midterm.y2018_spring.p8.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p8

@[expose] public section

/-!
# MA127 2018 春 期中 第八题（临界点与二阶导数判别）

原题面：求函数 $f(x,y)=x^4+y^4+4xy$ 的临界点，并用二阶导数判别法
把每个临界点分类为鞍点、局部极大点或局部极小点。

答案：
- 临界点集为 $\{(0,0),(1,-1),(-1,1)\}$；
- $(0,0)$ 为鞍点（非局部极小、非局部极大）；
- $(1,-1)$ 与 $(-1,1)$ 为局部极小点。

判别：$f_{xx}=12x^2$、$f_{yy}=12y^2$、$f_{xy}=4$，
$H=f_{xx}f_{yy}-f_{xy}^2=144x^2y^2-16$。
$(0,0)$ 处 $H=-16<0$（鞍点）；$(1,-1)$、$(-1,1)$ 处 $H=128>0$
且 $f_{xx}=12>0$（局部极小）。
例如在原点沿 $y=0$ 有 $f=x^4>0$，沿 $y=-x$ 有 $f=2x^4-4x^2<0$
（$0<|x|<\sqrt2$），故原点非极值点。

形式化约定：
- 函数 `f8` 见 `defs.lean`；
- “临界点”用 Fréchet 导数 `fderiv ℝ f8 (x,y)=0` 表述；
- 分类用 `IsLocalMin` / `IsLocalMax` 的否定表述鞍点。
-/

/-- 第 8 题：$f8$ 的临界点恰为 $(0,0),(1,-1),(-1,1)$；
$(0,0)$ 为鞍点，$(1,-1)$ 与 $(-1,1)$ 为局部极小点。 -/
abbrev p8_stmt : Prop :=
  (∀ x y : ℝ,
      fderiv ℝ f8 (x, y) = 0 ↔
        (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1)) ∧
    (¬ IsLocalMin f8 (0, 0) ∧ ¬ IsLocalMax f8 (0, 0)) ∧
    IsLocalMin f8 (1, -1) ∧
    IsLocalMin f8 (-1, 1)

end

end awesome_exams.ma127.midterm.y2018_spring.p8
