module

public import Mathlib.Basic.Real.Basic -- shake: keep
public import Mathlib.Data.Fintype.Basic -- shake: keep
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs -- shake: keep
import Mathlib.Probability.Process.Indistinguishable -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_10

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- 容量为 $10$ 的样本均值 $\bar X=\frac1{10}\sum_{i=1}^{10}X_i$。 -/
noncomputable def sampleMean210 (x : Fin 10 → ℝ) : ℝ :=
  (1 / 10) * ∑ i : Fin 10, x i

/-- 第 2-10 题考察的统计量
$\sum_{i=1}^{10}X_i^2-10(\bar X)^2$。 -/
noncomputable def statistic210 (x : Fin 10 → ℝ) : ℝ :=
  (∑ i : Fin 10, (x i) ^ 2) - 10 * (sampleMean210 x) ^ 2

end

end awesome_exams.ma212.final.y2020_spring.p2_10
