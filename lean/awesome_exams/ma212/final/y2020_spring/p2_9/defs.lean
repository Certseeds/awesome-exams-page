module

public import Mathlib.MeasureTheory.Measure.WithDensity -- shake: keep
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis -- shake: keep
public import Mathlib.MeasureTheory.Constructions.Pi -- shake: keep
import Mathlib.Probability.Process.Indistinguishable -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_9

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- $U(-1,1)$ 的密度函数（区间长度 $2$，密度 $1/2$）。 -/
noncomputable def uniformDensity29 (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 then 1 / 2 else 0

/-- $U(-1,1)$ 的分布测度（显式密度对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def uniformMeasure29 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (uniformDensity29 x))

/-- 容量为 $20$ 的独立同分布 $U(-1,1)$ 样本联合分布（乘积测度）。 -/
noncomputable def productUniform29 : Measure (Fin 20 → ℝ) :=
  Measure.pi (fun _ : Fin 20 => uniformMeasure29)

/-- 样本均值 $\bar X=\frac1{20}\sum_{i=1}^{20}X_i$。 -/
noncomputable def sampleMean29 (x : Fin 20 → ℝ) : ℝ :=
  (1 / 20) * ∑ i : Fin 20, x i

end

end awesome_exams.ma212.final.y2020_spring.p2_9
