module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_4

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 第 1-4 题的两组独立样本空间：前 9 个坐标是 $X_1,\dots,X_9$，
后 9 个坐标是 $Y_1,\dots,Y_9$。 -/
abbrev SampleSpace14 := (Fin 9 → ℝ) × (Fin 9 → ℝ)

/-- 两组样本的联合分布：$X_1,\dots,X_9,Y_1,\dots,Y_9$ 独立同分布于
$N(0,3^2)=N(0,9)$（Mathlib 中 `gaussianReal 0 9` 的第二个参数为方差）。 -/
noncomputable def sampleMeasure14 : Measure SampleSpace14 :=
  (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))).prod
    (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0)))

/-- 样本 $X_i$ 作为样本空间上的随机变量。 -/
def X14 (i : Fin 9) (p : SampleSpace14) : ℝ := p.1 i

/-- 样本 $Y_i$ 作为样本空间上的随机变量。 -/
def Y14 (i : Fin 9) (p : SampleSpace14) : ℝ := p.2 i

/-- 统计量
$U=\frac{\sum_{i=1}^{9}X_i}{\sqrt{\sum_{i=1}^{9}Y_i^2}}$。 -/
noncomputable def U14 (p : SampleSpace14) : ℝ :=
  (∑ i : Fin 9, X14 i p) / Real.sqrt (∑ i : Fin 9, (Y14 i p) ^ 2)

/-- 自由度为 $9$ 的 Student $t$ 分布的密度函数（显式密度定义）：
$$
f_{t(9)}(x)=\frac{\Gamma(5)}{\sqrt{9\pi}\,\Gamma(9/2)}
\left(1+\frac{x^2}{9}\right)^{-5}.
$$ -/
noncomputable def studentT9Density14 (x : ℝ) : ℝ :=
  Real.Gamma 5 / (Real.sqrt (9 * Real.pi) * Real.Gamma (9 / 2)) /
    (1 + x ^ 2 / 9) ^ (5 : ℕ)

/-- 自由度为 $9$ 的 Student $t$ 分布测度（由显式密度对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def studentTMeasure14 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (studentT9Density14 x))

end

end awesome_exams.ma212.final.y2020_spring.p1_4
