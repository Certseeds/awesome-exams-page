module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-7 的给定概念

原题面：设 $X_1,X_2,\cdots,X_n,\cdots$ 是相互独立的随机变量序列，
且服从参数为 $\lambda=2$ 的泊松分布，则 $\frac1n\sum_{i=1}^n X_i^2$
依概率收敛于 $\underline{\quad\quad\quad}$。

独立计算：对 $X\sim\mathrm{Poisson}(\lambda)$，
$E[X]=\lambda$，$D[X]=\lambda$，故
$$E[X^2]=D[X]+(E[X])^2=\lambda+\lambda^2=2+4=6.$$
由辛钦大数定律，独立同分布的 $X_i^2$ 的样本均值
$\frac1n\sum_{i=1}^n X_i^2$ 依概率收敛于 $E[X^2]=6$。

形式化约定：泊松分布使用 `ProbabilityTheory.poissonMeasure 2` 映入 $\mathbb R$；
依概率收敛使用 `MeasureTheory.TendstoInMeasure`。
-/

/-- 参数为 `r` 的泊松分布映入 $\mathbb R$ 的测度。 -/
noncomputable def poissonReal (r : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)

end

end awesome_exams.ma212.final.y2022_fall.p2_7
