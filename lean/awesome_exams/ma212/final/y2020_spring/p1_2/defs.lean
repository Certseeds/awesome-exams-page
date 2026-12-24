module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_2

@[expose] public section

open MeasureTheory

/-- 题设中含参数 $c$ 的密度函数
$f_c(x)=\begin{cases}c e^{-2x},&x\ge 0,\\0,&x<0.\end{cases}$ -/
noncomputable def density12 (c x : ℝ) : ℝ :=
  if 0 ≤ x then c * Real.exp (-2 * x) else 0

/-- 由密度函数 $f_c$ 定义在 $\mathbb R$ 上的测度（对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def measure12 (c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (density12 c x))

end

end awesome_exams.ma212.final.y2020_spring.p1_2
