module

public import awesome_exams.ma117.final.y2019_fall.p5.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p5

@[expose] public section

/-!
# 第 5 题

题面：求 $y=|x^2-4|$ 与 $y=\frac{x^2}{2}+4$ 所围区域面积。
两曲线在 $x=-4,0,4$ 相交，所围面积为
$\int_{-4}^4(\frac{x^2}{2}+4-|x^2-4|)\,dx=64/3$。
-/

/-- 第 5 题命题：两曲线满足 `lowerCurve x ≤ upperCurve x ↔ x ∈ [-4, 4]`，
所围区域面积为 $\frac{64}{3}$。 -/
abbrev p5_stmt : Prop :=
  (∀ x : ℝ, lowerCurve x ≤ upperCurve x ↔ x ∈ Set.Icc (-4 : ℝ) 4) ∧
    (∫ x in (-4 : ℝ)..(4 : ℝ), (upperCurve x - lowerCurve x)) = 64 / 3

end

end awesome_exams.ma117.final.y2019_fall.p5
