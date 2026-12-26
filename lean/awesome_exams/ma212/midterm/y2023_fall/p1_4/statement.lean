module

public import awesome_exams.ma212.midterm.y2023_fall.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-4

原题面：区域 $D$ 由曲线 $y=1/x$ 与直线 $y=0,\ x=1,\ x=e^2$ 围成，
$(X,Y)$ 在 $D$ 上服从均匀分布，求 $X$ 的边缘密度在 $x=2$ 处的值
$f_X(2)$。

独立核算与答案：$D$ 的面积为
$\int_1^{e^2}\frac1x\,dx=2$，故联合密度为 $1/2$（在 $D$ 上）。
固定 $x\in(1,e^2)$ 时 $y\in(0,1/x)$，于是
$f_X(x)=\int_0^{1/x}\frac12\,dy=\frac{1}{2x}$，
故 $f_X(2)=\frac14$。正确选项为 (B)。
-/

/-- 选择题 1-4（选项 (B)）：$D$ 上均匀分布的 $X$ 边缘密度为
$1/(2x)$（$1<x<e^2$），特别地 $f_X(2)=1/4$。 -/
abbrev p1_4_stmt : Prop :=
  IsProbabilityMeasure uniform14 ∧
  (∀ x : ℝ, 1 < x → x < Real.exp 2 →
    marginalDensityX14 x = 1 / (2 * x)) ∧
  marginalDensityX14 2 = 1 / 4

end

end awesome_exams.ma212.midterm.y2023_fall.p1_4
