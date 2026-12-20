module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_2

@[expose] public section

/-- 函数 `φ : ℝ → ℝ` 有间断点（不连续点）。 -/
def HasDiscontinuityPoint (φ : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ, ¬ ContinuousAt φ x₀

end

end awesome_exams.ma117.final.y2015_fall.p1_2
