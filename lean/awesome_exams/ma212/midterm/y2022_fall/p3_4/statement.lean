module

public import awesome_exams.ma212.midterm.y2022_fall.p3_4.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-4

原题面：$X$ 的密度为 $kx^2$（$0\le x<3$）；
$Y=2$（$X\le1$）、$X$（$1<X<2$）、$1$（$X\ge2$）。
(1) 求 $k$；(2) 求 $Y$ 的分布函数；(3) 求 $P(X\le Y)$。

独立核算与答案：(1) $k=1/9$；
(2) $F_Y(y)=0$（$y<1$）、$(y^3+18)/27$（$1\le y<2$）、
$1$（$y\ge2$）；
(3) $P(X\le Y)=P(X<2)=8/27$。
-/

/-- 解答题 3-4(1)：归一化给出 $k=1/9$。 -/
abbrev p3_4_1_stmt : Prop :=
  (∀ k : ℝ, (∫ x in (0 : ℝ)..3, k * x ^ 2) = 1 → k = 1 / 9) ∧
  (∀ k : ℝ, IsProbabilityMeasure (measureX34 k) ↔ k = 1 / 9)

/-- 解答题 3-4(2)：$Y$ 的分布函数为 `cdfY34`。 -/
abbrev p3_4_2_stmt : Prop :=
  IsProbabilityMeasure lawY34 ∧
  (∀ y : ℝ, lawY34.real (Set.Iic y) = cdfY34 y)

/-- 解答题 3-4(3)：$P(X\le Y)=8/27$。 -/
abbrev p3_4_3_stmt : Prop :=
  (measureX34 ((1 : ℝ) / 9)).real {x : ℝ | x ≤ mapY34 x} = 8 / 27

/-- 解答题 3-4 三个小问的合取。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt ∧ p3_4_3_stmt

end

end awesome_exams.ma212.midterm.y2022_fall.p3_4
