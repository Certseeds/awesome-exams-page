module

public import awesome_exams.ma212.midterm.y2021_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-5

原题面：设随机变量 $X\sim N(-3,25)$，且 $Y=-2(X+3)$，
则 $Y$ 服从的分布为 $Y\sim\underline{\quad\quad\quad}$。

独立核算与答案：$X+3\sim N(0,25)$，再乘以 $-2$ 得
$Y\sim N(0,4\cdot25)=N(0,100)$。故填 $N(0,100)$。
题面中 $N(-3,25)$ 的第二参数按方差解释（否则答案与选项不符）。
-/

/-- 填空题 2-5：$X\sim N(-3,25)$ 时 $Y=-2(X+3)\sim N(0,100)$。 -/
abbrev p2_5_stmt : Prop :=
  IsProbabilityMeasure lawY25 ∧
    lawY25 = gaussianReal (0 : ℝ) (100 : ℝ≥0)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_5
