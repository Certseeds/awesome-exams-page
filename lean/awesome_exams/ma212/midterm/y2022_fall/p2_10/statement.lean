module

public import awesome_exams.ma212.midterm.y2022_fall.p2_10.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-10

原题面：设 $(X,Y)\sim N(1,0;1,1;0)$，求 $P\{XY-Y<0\}$。

独立核算与答案：$X\sim N(1,1)$、$Y\sim N(0,1)$ 且独立。
令 $U=X-1$，则 $U,Y$ 独立同服从 $N(0,1)$，且
$XY-Y=YU$；由对称性 $P(YU<0)=1/2$。
-/

/-- 填空题 2-10：对 $X\sim N(1,1)$、$Y\sim N(0,1)$ 独立，
$P(XY-Y<0)=1/2$。 -/
abbrev p2_10_stmt : Prop :=
  IsProbabilityMeasure joint210 ∧
  joint210.real {p : ℝ × ℝ | p.1 * p.2 - p.2 < 0} = 1 / 2

end

end awesome_exams.ma212.midterm.y2022_fall.p2_10
