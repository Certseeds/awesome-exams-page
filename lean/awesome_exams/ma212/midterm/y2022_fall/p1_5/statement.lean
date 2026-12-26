module

public import awesome_exams.ma212.midterm.y2022_fall.p1_5.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-5

原题面：$(X,Y)$ 的联合分布律为
$P(X=x,Y=y)=\frac{x+y}{30}$，$x=0,1,2,3$，$y=0,1,2$，
求 $P(X>Y)$。

独立核算与答案：总权重为 $1$；满足 $x>y$ 的结果权重和为
$$(1+2+3)+(3+4)+5=18,$$
故 $P(X>Y)=18/30=3/5$，正确选项为 (C)。
-/

/-- 选择题 1-5：联合分布总概率为 $1$，且 $P(X>Y)=3/5$。 -/
abbrev p1_5_stmt : Prop :=
  IsProbabilityMeasure joint15 ∧
  joint15.real Set.univ = 1 ∧
  joint15.real {p : Fin 4 × Fin 3 | xVal15 p > yVal15 p} = 3 / 5

end

end awesome_exams.ma212.midterm.y2022_fall.p1_5
