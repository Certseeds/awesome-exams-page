module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_3

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- 两个实值随机变量在概率测度 `μ` 下不相关：其协方差为零。 -/
def Uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) : Prop :=
  covariance X Y μ = 0

end

end awesome_exams.ma212.final.y2020_spring.p1_3
