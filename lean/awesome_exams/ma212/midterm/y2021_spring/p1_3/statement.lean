module

public import awesome_exams.ma212.midterm.y2021_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-3

原题面：设随机变量 $X\sim N(0,4)$、$Y\sim N(1,4)$ 且相互独立，则 $X-Y$
服从（ ）
(A) $N(-1,0)$；(B) $N(-1,32)$；(C) $N(-1,8)$；(D) $N(1,8)$。

独立核算与答案：独立正态变量之差仍为正态，且
$E(X-Y)=0-1=-1$、$D(X-Y)=D(X)+D(Y)=4+4=8$，故
$X-Y\sim N(-1,8)$，正确选项为 (C)。

建模说明：`gaussianReal μ v` 的第二参数 `v` 为方差。
-/

/-- 选择题 1-3（选项 (C)）：独立 $X\sim N(0,4)$、$Y\sim N(1,4)$ 时，
$X-Y\sim N(-1,8)$。 -/
abbrev p1_3_stmt : Prop :=
  IsProbabilityMeasure normalPair13 ∧
    diffLaw13 = gaussianReal (-1 : ℝ) (8 : ℝ≥0)

end

end awesome_exams.ma212.midterm.y2021_spring.p1_3
