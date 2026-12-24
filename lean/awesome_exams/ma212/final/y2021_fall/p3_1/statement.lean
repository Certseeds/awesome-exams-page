module

public import awesome_exams.ma212.final.y2021_fall.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-1

原题面：将 3 个一样的球随机地放入 4 个杯子中去，求杯中球的最大个数分别为
$1,2,3$ 的概率。

独立核算与答案：按 3 个相同球在 4 个杯子中的占用向量等可能（共
$\binom63=20$ 种）：
- 最大数为 $1$：$\frac{\binom43}{20}=\frac{4}{20}=\frac15$；
- 最大数为 $2$：$\frac{4\cdot3}{20}=\frac{12}{20}=\frac35$；
- 最大数为 $3$：$\frac4{20}=\frac15$。
-/

/-- 3-1 题：杯中球的最大个数分别为 $1,2,3$ 的概率为
$\frac15,\frac35,\frac15$。 -/
abbrev p3_1_stmt : Prop :=
  prob31 1 = (1 : ℝ) / 5 ∧
  prob31 2 = (3 : ℝ) / 5 ∧
  prob31 3 = (1 : ℝ) / 5

end

end awesome_exams.ma212.final.y2021_fall.p3_1
