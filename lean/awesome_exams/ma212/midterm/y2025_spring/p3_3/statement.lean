module

public import awesome_exams.ma212.midterm.y2025_spring.p3_3.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-3

原题面：10 张券中 3 张一等奖、4 张二等奖、3 张谢谢参与；不放回抽 2 张。
$X$=抽到一等奖数，$Y$=抽到二等奖数。
(1) 求 $(X,Y)$ 联合分布表并验证合法性；
(2) 求边际分布并判断独立性；
(3) 求 $Z=X+Y$ 的分布。

独立核算与答案：
(1) 非零联合概率为
$(0,0):1/15$、$(2,0):1/15$、$(0,2):2/15$、
$(1,0):1/5$、$(0,1):4/15$、$(1,1):4/15$，和为 $1$。
(2) $X$ 分布 $(7/15,7/15,1/15)$，$Y$ 分布 $(1/3,8/15,2/15)$；
$P(1,1)=4/15\ne(7/15)(8/15)$，故不独立。
(3) $Z=X+Y$ 的分布为 $(1/15,7/15,7/15)$（对应 $Z=0,1,2$）。
-/

/-- 解答题 3-3(1)：联合测度为概率测度，且联合概率与给定分布表一致。 -/
abbrev p3_3_1_stmt : Prop :=
  IsProbabilityMeasure measure33 ∧
  measure33.real Set.univ = 1 ∧
  (∀ i j : Fin 3, probJoint33 i j = weight33 i j)

/-- 解答题 3-3(2)：$X,Y$ 的边际分布分别为
$(7/15,7/15,1/15)$、$(1/3,8/15,2/15)$，且不独立。 -/
abbrev p3_3_2_stmt : Prop :=
  probX33 0 = 7 / 15 ∧
  probX33 1 = 7 / 15 ∧
  probX33 2 = 1 / 15 ∧
  probY33 0 = 1 / 3 ∧
  probY33 1 = 8 / 15 ∧
  probY33 2 = 2 / 15 ∧
  (∃ i j : Fin 3, probJoint33 i j ≠ probX33 i * probY33 j)

/-- 解答题 3-3(3)：$Z=X+Y$ 分布为
$P(Z=0)=1/15$、$P(Z=1)=7/15$、$P(Z=2)=7/15$。 -/
abbrev p3_3_3_stmt : Prop :=
  probZ33 0 = 1 / 15 ∧ probZ33 1 = 7 / 15 ∧ probZ33 2 = 7 / 15

/-- 解答题 3-3 三个小问的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.midterm.y2025_spring.p3_3
