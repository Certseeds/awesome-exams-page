module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import awesome_exams.ma212.midterm.y2020_unknown.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-5

原题面：$(X,Y)$ 的联合概率质量函数为
$P(0,0)=1/4,\ P(0,1)=1/4,\ P(1,0)=0,\ P(1,1)=1/2$。
设 $F(x,y)$ 为 $(X,Y)$ 的联合分布函数，则
$F(\frac12,1)=\underline{\quad\quad\quad}$。

答案：$1/2$。$F(\frac12,1)=P(X\le\frac12,\ Y\le1)$；
因 $X$ 只取 $0,1$，$X\le\frac12$ 等价于 $X=0$，而 $Y\le1$ 恒成立，
故概率为 $P(0,0)+P(0,1)=1/4+1/4=1/2$。
-/

/-- 填空题 2-5：给定联合分布律，$F(1/2,1)=1/2$。 -/
abbrev p2_5_stmt : Prop :=
  IsProbabilityMeasure jointMeasure25 ∧ cdf25 (1 / 2) 1 = 1 / 2

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_5
