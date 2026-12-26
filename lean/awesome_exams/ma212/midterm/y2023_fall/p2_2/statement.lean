module

public import awesome_exams.ma212.midterm.y2023_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-2

原题面：将 3 双不同筷子（共 6 支）随机分给 3 个人，每人 2 支，
则至少有一人拿到同一双筷子的概率为 $\underline{\quad\quad\quad}$。

独立核算与答案：满足每人 2 支的等可能分配共
$6!/(2!2!2!)=90$ 种；无人拿到同一双的分配数为
$3!\cdot2^3=48$，故至少一人拿到同一双的概率为
$$1-\frac{48}{90}=\frac{42}{90}=\frac7{15}.$$
-/

/-- 填空题 2-2：条件于每人恰得 2 支，至少一人拿到同一双筷子的概率为
$7/15$。 -/
abbrev p2_2_stmt : Prop :=
  IsProbabilityMeasure assignmentMeasure22 ∧
  assignmentMeasure22.real eachTwo22 ≠ 0 ∧
  assignmentMeasure22.real (atLeastOnePair22 ∩ eachTwo22) /
    assignmentMeasure22.real eachTwo22 = 7 / 15

end

end awesome_exams.ma212.midterm.y2023_fall.p2_2
