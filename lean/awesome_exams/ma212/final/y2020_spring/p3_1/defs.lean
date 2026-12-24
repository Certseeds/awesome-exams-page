module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_1

@[expose] public section

open MeasureTheory

/-- 原随机变量 $X$ 的密度函数 $f(x)=\frac12 e^{-|x|}$（$-\infty<x<\infty$）。 -/
noncomputable def laplaceDensity31 (x : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-|x|)

/-- 由密度 `laplaceDensity31` 定义的 $X$ 的分布测度。 -/
noncomputable def laplaceMeasure31 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (laplaceDensity31 x))

/-- $Y=X^2$ 的密度函数：
$g(y)=\begin{cases}\frac{1}{2\sqrt y}e^{-\sqrt y},&y>0,\\0,&y\le0.\end{cases}$ -/
noncomputable def imageDensity31 (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-Real.sqrt y) / (2 * Real.sqrt y) else 0

/-- 由密度 `imageDensity31` 定义的 $Y=X^2$ 的目标分布测度。 -/
noncomputable def imageMeasure31 : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (imageDensity31 y))

end

end awesome_exams.ma212.final.y2020_spring.p3_1
