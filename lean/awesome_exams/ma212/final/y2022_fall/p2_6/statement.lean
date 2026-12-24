module

public import awesome_exams.ma212.final.y2022_fall.p2_6.defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-6

原题面：设 $(X,Y)$ 服从分布 $N(3,1,1^2,1^2,0)$，令 $U=X+Y,\ V=X-Y$，
则 $(U,V)$ 服从分布 $\underline{\quad\quad\quad}$。

独立计算与答案：由 $X,Y$ 相互独立且均方差为 $1$，得
$E[U]=4,\ E[V]=2,\ D[U]=D[V]=2$，且
$\operatorname{Cov}(U,V)=D[X]-D[Y]=0$。$(U,V)$ 仍为二元正态，故
$(U,V)\sim N(4,2,2,2,0)$（均值为 $(4,2)$，方差为 $(2,2)$，相关系数为 $0$）。

形式化约定：命题断言把 `bivariateNormal 3 1 1 1 0` 经映射
$(x,y)\mapsto(x+y,x-y)$ 推前得到 `bivariateNormal 4 2 2 2 0`。
-/

/-- 填空题 2-6：若 $(X,Y)\sim N(3,1,1,1,0)$，则
$(X+Y,X-Y)\sim N(4,2,2,2,0)$。 -/
abbrev p2_6_stmt : Prop :=
  (bivariateNormal 3 1 1 1 0).map (fun p : ℝ × ℝ => (p.1 + p.2, p.1 - p.2)) =
    bivariateNormal 4 2 2 2 0

end

end awesome_exams.ma212.final.y2022_fall.p2_6
