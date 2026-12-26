module

public import awesome_exams.ma212.midterm.y2025_spring.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-4

原题面：设 $X\sim N(0,1)$。
(1) 求 $Y=e^X$ 的概率密度函数；
(2) 求 $Y=X^2+1$ 的概率密度函数。

独立核算与答案：
(1) $f_Y(y)=\dfrac{1}{y\sqrt{2\pi}}
\exp\!\left(-\dfrac{(\ln y)^2}{2}\right)$（$y>0$），其余为 $0$。
(2) $f_Y(y)=\dfrac{1}{\sqrt{2\pi(y-1)}}
\exp\!\left(-\dfrac{y-1}{2}\right)$（$y>1$），其余为 $0$。
-/

/-- 解答题 3-4(1)：$e^X$ 的分布支撑于 $(0,\infty)$，且密度为
$\frac{1}{y\sqrt{2\pi}}e^{-(\ln y)^2/2}$。 -/
abbrev p3_4_1_stmt : Prop :=
  IsProbabilityMeasure normal34 ∧
  IsProbabilityMeasure lawExpX34 ∧
  lawExpX34.real (Set.Ioi (0 : ℝ)) = 1 ∧
  lawExpX34 = volume.withDensity
    (fun y : ℝ => ENNReal.ofReal (pdfExpX34 y))

/-- 解答题 3-4(2)：$X^2+1$ 的分布支撑于 $(1,\infty)$，且密度为
$\frac{1}{\sqrt{2\pi(y-1)}}e^{-(y-1)/2}$。 -/
abbrev p3_4_2_stmt : Prop :=
  IsProbabilityMeasure lawSquarePlusOne34 ∧
  lawSquarePlusOne34.real (Set.Ioi (1 : ℝ)) = 1 ∧
  lawSquarePlusOne34 = volume.withDensity
    (fun y : ℝ => ENNReal.ofReal (pdfSquarePlusOne34 y))

/-- 解答题 3-4 两个小问的合取。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.midterm.y2025_spring.p3_4
