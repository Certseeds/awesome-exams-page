module

public import awesome_exams.ma212.midterm.y2022_fall.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-6

原题面：设随机变量 $X\sim N(0,1)$，求 $Y=-3X+2$ 的分布。

独立核算与答案：正态变量的线性变换仍为正态，均值为
$-3\cdot0+2=2$，方差为 $(-3)^2\cdot1=9$，故
$Y\sim N(2,9)$。
-/

/-- 填空题 2-6：$X\sim N(0,1)$ 时 $Y=-3X+2\sim N(2,9)$
（第二参数为方差）。 -/
abbrev p2_6_stmt : Prop :=
  IsProbabilityMeasure lawX26 ∧
  IsProbabilityMeasure lawY26 ∧
  lawY26 = gaussianReal (2 : ℝ) (9 : ℝ≥0)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_6
