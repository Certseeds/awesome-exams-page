module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_7

@[expose] public section

open MeasureTheory

/-- 第 2-7 题给定的密度函数
$p(x)=\begin{cases}\frac12,&0<x<2,\\0,&\text{其他}.\end{cases}$
（即 $U(0,2)$ 的密度）。 -/
noncomputable def density27 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then 1 / 2 else 0

/-- 由 `density27` 定义的分布测度。 -/
noncomputable def measure27 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (density27 x))

end

end awesome_exams.ma212.final.y2020_spring.p2_7
