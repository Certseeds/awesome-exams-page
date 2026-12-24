module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-9 的给定对象

题面：设 $X_1,X_2,\cdots,X_n\ (n\ge 2)$ 为来自总体 $X\sim N(0,1)$ 的样本，
$\bar X$ 和 $S^2$ 分别为样本均值和样本方差，则
$$\frac{(n-1)X_1^2}{\sum_{i=2}^n X_i^2}$$
服从的分布为 $\underline{\quad\quad\quad}$（请写出分布类型及其参数）。

Mathlib 没有内建的 $F$ 分布，这里按显式密度严格定义自由度为
$(d_1,d_2)$ 的 $F$ 分布测度 `fMeasure d1 d2`。同时对 $\chi^2$ 分布也给出
显式密度定义（供对照与书写）。
-/

/-- 自由度为 $k$ 的卡方分布 $\chi^2(k)$ 的密度函数。 -/
noncomputable def chiSquarePDF (k x : ℝ) : ℝ :=
  if 0 < x then
    Real.rpow x (k / 2 - 1) * Real.exp (-x / 2) /
      (Real.rpow 2 (k / 2) * Real.Gamma (k / 2))
  else 0

/-- 自由度为 $k$ 的卡方分布测度（对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def chiSquareMeasure (k : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (chiSquarePDF k x))

/-- 自由度为 $(d_1,d_2)$ 的 $F$ 分布的密度函数
$$
\frac{\Gamma((d_1+d_2)/2)}{\Gamma(d_1/2)\Gamma(d_2/2)}
\left(\frac{d_1}{d_2}\right)^{d_1/2}
x^{d_1/2-1}\left(1+\frac{d_1}{d_2}x\right)^{-(d_1+d_2)/2},
\quad x>0.
$$ -/
noncomputable def fPDF (d1 d2 x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma ((d1 + d2) / 2) /
        (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2)) *
      Real.rpow (d1 / d2) (d1 / 2) *
      Real.rpow x (d1 / 2 - 1) *
      Real.rpow (1 + (d1 / d2) * x) (-(d1 + d2) / 2)
  else 0

/-- 自由度为 $(d_1,d_2)$ 的 $F$ 分布测度（由显式密度定义）。 -/
noncomputable def fMeasure (d1 d2 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fPDF d1 d2 x))

end

end awesome_exams.ma212.final.y2022_spring.p2_9
