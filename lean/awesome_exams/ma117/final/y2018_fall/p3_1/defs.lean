module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p3_1

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 选择题 3-1 的给定对象

题面给出三个对称区间上的定积分：
$$a=\int_{-\pi/2}^{\pi/2}\frac{\sin x}{1+x^2}\cos^4x\,dx,\quad
b=\int_{-\pi/2}^{\pi/2}(\sin^3x+\cos^4x)\,dx,\quad
c=\int_{-\pi/2}^{\pi/2}(x^2\sin^3x-\cos^4x)\,dx.$$
-/

/-- 3-1 中的积分 $a$。 -/
noncomputable def a : ℝ :=
  ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
    (Real.sin x / (1 + x ^ 2)) * Real.cos x ^ 4

/-- 3-1 中的积分 $b$。 -/
noncomputable def b : ℝ :=
  ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
    (Real.sin x ^ 3 + Real.cos x ^ 4)

/-- 3-1 中的积分 $c$。 -/
noncomputable def c : ℝ :=
  ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
    (x ^ 2 * Real.sin x ^ 3 - Real.cos x ^ 4)

end

end awesome_exams.ma117.final.y2018_fall.p3_1
