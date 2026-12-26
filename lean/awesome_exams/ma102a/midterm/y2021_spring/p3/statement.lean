module

public import awesome_exams.ma102a.midterm.y2021_spring.p3.defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p3

open MeasureTheory

@[expose] public section

/-!
# MA102a 2021 春 期中 第三题：命题陈述

旋转体体积用三维 Lebesgue 测度 `volume` 精确表示，结果等于 $\dfrac{320}{3}\pi$。
等价地（圆盘/圆环法）：截面外半径为 $\sqrt{x+1}$（$x \in [-1, 15]$），
内半径在 $x \in [11, 15]$ 上为 $x - 11$，故体积为
$\pi \int_{-1}^{15} (x+1)\,dx - \pi \int_{11}^{15} (x-11)^2\,dx
= 128\pi - \frac{64}{3}\pi = \frac{320}{3}\pi$。
-/

/-- 第三题命题：旋转体的三维体积为 $\frac{320}{3}\pi$。 -/
abbrev p3_stmt : Prop :=
  MeasureTheory.volume (revolveX region) = ENNReal.ofReal (320 * Real.pi / 3)

end

end awesome_exams.ma102a.midterm.y2021_spring.p3
