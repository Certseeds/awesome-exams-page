module

public import awesome_exams.ma212.midterm.y2023_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-5

原题面：抛一枚公平硬币 10 次。记 $A$ 为总共恰有 2 次正面的事件，
$B$ 为前 5 次全为反面的事件，则 $P(B\mid A)=\underline{\quad\quad\quad}$。

独立核算与答案：在 $A$（恰 2 正，共 $\binom{10}2=45$ 种结果）中，
前 5 次全反面的结果有 $\binom52=10$ 种，故
$P(B\mid A)=10/45=2/9$。
-/

/-- 填空题 2-5：公平硬币抛 10 次，$P(\text{前5次全反}\mid\text{恰2正})=2/9$。 -/
abbrev p2_5_stmt : Prop :=
  IsProbabilityMeasure coinMeasure25 ∧
  coinMeasure25.real eventA25 ≠ 0 ∧
  coinMeasure25.real (eventA25 ∩ eventB25) / coinMeasure25.real eventA25 =
    2 / 9

end

end awesome_exams.ma212.midterm.y2023_fall.p2_5
