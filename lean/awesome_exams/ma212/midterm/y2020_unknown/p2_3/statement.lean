module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-3

原题面：抛一枚硬币 5 次，求至少出现 2 次正面且至少出现 2 次反面的概率。

答案：$5/8$。5 次抛掷中正面数 $H$ 只能为 $0,\dots,5$。
至少 2 次正面且至少 2 次反面即 $2\le H\le3$，故
$$P(2\le H\le3)=\frac{\binom52+\binom53}{2^5}
=\frac{10+10}{32}=\frac58.$$
-/

/-- 填空题 2-3：5 次均匀抛硬币中至少 2 正且至少 2 反的概率为
$5/8$。 -/
abbrev p2_3_stmt : Prop :=
  IsProbabilityMeasure coinTossMeasure23 ∧
    coinTossMeasure23.real {r : Fin 5 → Bool | 2 ≤ heads23 r ∧ heads23 r ≤ 3} =
      5 / 8

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_3
