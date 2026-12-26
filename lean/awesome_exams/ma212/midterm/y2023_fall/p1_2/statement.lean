module

public import awesome_exams.ma212.midterm.y2023_fall.p1_2.defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-2

原题面：若 $F(x)=\frac{2}{2+x^2}$ 是随机变量 $X$ 的分布函数，
则 $X$ 的取值范围是（ ）
(A) $(-\infty,\infty)$；(B) $(0,\infty)$；
(C) $(-\infty,0)$；(D) $(0,1)$。

独立核算与答案（含回忆版疑点）：原式在全实轴上并非分布函数
（$x\to+\infty$ 时极限为 $0$ 而非 $1$，且 $x>0$ 上递减）。
回忆版应漏写了分段：按题意为
$F(x)=2/(2+x^2)$（$x\le0$）、$F(x)=1$（$x>0$）。
修正后的函数是分布函数且 $P(X>0)=0$、$P(X<0)=1$，
即 $X$ 取值于 $(-\infty,0)$，正确选项为 (C)。
-/

/-- 选择题 1-2（选项 (C)）：原式 $2/(2+x^2)$ 不能是分布函数；
按题目的分段解释，$X$ 的分布支撑于 $(-\infty,0)$。 -/
abbrev p1_2_stmt : Prop :=
  ¬ (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ x : ℝ, rawF12 x = μ.real (Set.Iic x)) ∧
  (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ x : ℝ, F12 x = μ.real (Set.Iic x)) ∧
    μ.real (Set.Ioi (0 : ℝ)) = 0 ∧
    μ.real (Set.Iio (0 : ℝ)) = 1 ∧
    (∀ x : ℝ, x < 0 → 0 < μ.real (Set.Iic x)))

end

end awesome_exams.ma212.midterm.y2023_fall.p1_2
