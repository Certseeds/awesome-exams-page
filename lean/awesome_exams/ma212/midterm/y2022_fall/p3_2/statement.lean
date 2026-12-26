module

public import awesome_exams.ma212.midterm.y2022_fall.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-2

原题面：盒 1 有 2 红 1 白，盒 2 红白各半；各取一球后混合，
再从两球中取一球。
(1) 求取到红球的概率；(2) 已知取到红球，求盒 1 取出的球为红的概率。

独立核算与答案：
(1) $\frac12(2/3+1/2)=7/12$；
(2) 按 12 个等可能结果计数，$P(\text{盒 1 红})=2/3$，
$P(\text{盒 1 红且最终红})=6/12=1/2$，故条件概率为
$(1/2)/(7/12)=6/7$。
-/

/-- 解答题 3-2(1)：最终取到红球的概率为 $7/12$。 -/
abbrev p3_2_1_stmt : Prop :=
  IsProbabilityMeasure spaceMeasure32 ∧
  spaceMeasure32.real {ω : State32 | finalRed32 ω} = 7 / 12

/-- 解答题 3-2(2)：中间计数与条件概率
$P(\text{盒 1 红}\mid\text{最终红})=6/7$。 -/
abbrev p3_2_2_stmt : Prop :=
  spaceMeasure32.real {ω : State32 | box1BallRed32 ω} = 2 / 3 ∧
  spaceMeasure32.real {ω : State32 | box1BallRed32 ω ∧ finalRed32 ω} = 1 / 2 ∧
  condProb32 {ω : State32 | box1BallRed32 ω}
    {ω : State32 | finalRed32 ω} = 6 / 7

/-- 解答题 3-2 两个小问的合取。 -/
abbrev p3_2_stmt : Prop := p3_2_1_stmt ∧ p3_2_2_stmt

end

end awesome_exams.ma212.midterm.y2022_fall.p3_2
