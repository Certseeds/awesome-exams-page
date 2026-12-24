module

public import Mathlib.Basic.Real.Basic -- shake: keep
import Mathlib.Probability.Process.Indistinguishable -- shake: keep
import Mathlib.Tactic.TypeStar -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_8

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- 第 2-8 题中考察的随机变量 $(3X-2)^2$。 -/
def squareAffine28 {Ω : Type*} (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => (3 * X ω - 2) ^ 2

end

end awesome_exams.ma212.final.y2020_spring.p2_8
