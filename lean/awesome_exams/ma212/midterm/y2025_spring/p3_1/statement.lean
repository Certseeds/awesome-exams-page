module

public import awesome_exams.ma212.midterm.y2025_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-1

原题面：盒中 4 红（1--4）、3 白（1--3）、2 黑（1--2）球，无放回依次取 3 球。
(1) 第三次才取到红球的概率；
(2) 已知第二次取到白球，第一次取到黑球的概率；
(3) 恰取到一红一白一黑的概率。

独立核算与答案：
(1) $\frac59\cdot\frac48\cdot\frac47=\frac{10}{63}$；
(2) $\frac{(2/9)(3/8)}{3/9}=\frac14$；
(3) $\frac{4\cdot3\cdot2\cdot3!}{9\cdot8\cdot7}=\frac27$。
均通过无放回有序抽取模型中的条件概率验证。
-/

/-- 解答题 3-1(1)：第三次才取到红球的概率为 $10/63$，
且均匀测度下互异事件概率为 $504/9^3=56/81$。 -/
abbrev p3_1_1_stmt : Prop :=
  IsProbabilityMeasure drawMeasure31 ∧
  drawMeasure31.real injective31 = 56 / 81 ∧
  drawProb31 firstRedAtThird31 = 10 / 63

/-- 解答题 3-1(2)：$P(\text{第二次白})=1/3$，且
$P(\text{第一次黑}\mid\text{第二次白})=1/4$。 -/
abbrev p3_1_2_stmt : Prop :=
  drawProb31 secondWhite31 = 1 / 3 ∧
    condProb31 firstBlack31 secondWhite31 = 1 / 4

/-- 解答题 3-1(3)：三次恰一红一白一黑的概率为 $2/7$。 -/
abbrev p3_1_3_stmt : Prop :=
  drawProb31 exactlyOneEach31 = 2 / 7

/-- 解答题 3-1 三个小问的合取。 -/
abbrev p3_1_stmt : Prop :=
  p3_1_1_stmt ∧ p3_1_2_stmt ∧ p3_1_3_stmt

end

end awesome_exams.ma212.midterm.y2025_spring.p3_1
