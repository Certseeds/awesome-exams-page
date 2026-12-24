module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_2

@[expose] public section

open MeasureTheory

/-- 第 3-2 题给定的联合密度
$f(x,y)=\begin{cases}3y,&0<x<2,\ 0<y<\frac x2,\\0,&\text{其他}.\end{cases}$ -/
noncomputable def jointDensity32 (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < p.1 / 2 then 3 * p.2 else 0

/-- 由联合密度 `jointDensity32` 定义的 $(X,Y)$ 的联合分布测度。 -/
noncomputable def jointMeasure32 : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity32 p))

/-- 边缘密度 $f_X(x)=\begin{cases}\frac{3x^2}{8},&0<x<2,\\0,&\text{其他}.\end{cases}$ -/
noncomputable def marginalXDensity32 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then 3 * x ^ 2 / 8 else 0

/-- 由 `marginalXDensity32` 定义的 $X$ 的边缘分布测度。 -/
noncomputable def marginalXMeasure32 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (marginalXDensity32 x))

/-- 边缘密度 $f_Y(y)=\begin{cases}6y(1-y),&0<y<1,\\0,&\text{其他}.\end{cases}$ -/
noncomputable def marginalYDensity32 (y : ℝ) : ℝ :=
  if 0 < y ∧ y < 1 then 6 * y * (1 - y) else 0

/-- 由 `marginalYDensity32` 定义的 $Y$ 的边缘分布测度。 -/
noncomputable def marginalYMeasure32 : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (marginalYDensity32 y))

end

end awesome_exams.ma212.final.y2020_spring.p3_2
