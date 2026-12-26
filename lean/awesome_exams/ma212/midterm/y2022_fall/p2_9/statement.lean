module

public import awesome_exams.ma212.midterm.y2022_fall.p2_9.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-9

原题面：区域 $D$ 由 $y=1/x$、$y=0$、$x=1$、$x=e^2$ 围成，
$(X,Y)$ 在 $D$ 上均匀分布，求 $f_{Y\mid X}(0.25\mid2)$。

独立核算与答案：$D$ 的面积为 $\int_1^{e^2}x^{-1}dx=2$，
故联合密度 $f=1/2$ 于 $D$。固定 $x=2$，
$f_X(2)=\int_0^{1/2}\frac12dy=1/4$，$f(2,0.25)=1/2$，
故 $f_{Y\mid X}(0.25\mid2)=2$。一般地
$f_X(x)=1/(2x)$（$1<x<e^2$），$f_{Y\mid X}(y\mid x)=x$
（$0<y<1/x$）。
-/

/-- 填空题 2-9：均匀分布测度归一化、边缘密度公式以及
条件密度在 $(y,x)=(0.25,2)$ 处为 $2$。 -/
abbrev p2_9_stmt : Prop :=
  IsProbabilityMeasure uniformD29 ∧
  uniformD29 = volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity29 p.1 p.2)) ∧
  (∀ x : ℝ, 1 < x → x < Real.exp 2 →
    marginalDensityX29 x = 1 / (2 * x)) ∧
  marginalDensityX29 2 = 1 / 4 ∧
  condDensityYGivenX29 (1 / 4) 2 = 2 ∧
  (∀ y : ℝ, 0 < y → y < 1 / 2 → condDensityYGivenX29 y 2 = 2)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_9
