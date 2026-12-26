module

public import awesome_exams.ma212.midterm.y2023_fall.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-6

原题面：$X\sim U(0,1)$、$Y\sim U(0,2)$ 独立。
(1) 求 $P(X\le Y)$；(2) 求 $X+Y$ 的分布函数。

独立核算与答案：(1) $P(X\le Y)=3/4$。
(2) $Z=X+Y$ 的分布函数为
$0$（$z<0$）；$z^2/4$（$0\le z\le1$）；$z/2-1/4$（$1\le z\le2$）；
$1-(3-z)^2/4$（$2\le z\le3$）；$1$（$z\ge3$）。
-/

/-- 解答题 3-6(1)：$P(X\le Y)=3/4$。 -/
abbrev p3_6_1_stmt : Prop :=
  IsProbabilityMeasure uniform36 ∧
  uniform36.real {p : ℝ × ℝ | p.1 ≤ p.2} = 3 / 4

/-- 解答题 3-6(2)：$Z=X+Y$ 的分布函数等于分段函数 `cdfZ36`。 -/
abbrev p3_6_2_stmt : Prop :=
  IsProbabilityMeasure lawZ36 ∧
  ∀ z : ℝ, lawZ36.real (Set.Iic z) = cdfZ36 z

/-- 解答题 3-6 两个小问的合取。 -/
abbrev p3_6_stmt : Prop := p3_6_1_stmt ∧ p3_6_2_stmt

end

end awesome_exams.ma212.midterm.y2023_fall.p3_6
