module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-9 的给定概念

原题面：设 $X_1,X_2,\cdots,X_n$ 为正态总体 $N(\mu,\sigma^2)$ 的一个样本，
则
$$\frac{n(\bar X-\mu)^2}{\sigma^2}+\frac{(n-1)S^2}{\sigma^2}$$
服从分布 $\underline{\quad\quad\quad}$。

独立计算：令 $Z_i=(X_i-\mu)/\sigma$，则 $Z_i$ 独立同分布于 $N(0,1)$。
有恒等分解
$$\frac{n(\bar X-\mu)^2}{\sigma^2}
 +\frac{(n-1)S^2}{\sigma^2}
 =\frac1n\left(\sum_{i=1}^n Z_i\right)^2
  +\sum_{i=1}^n (Z_i-\bar Z)^2
 =\sum_{i=1}^n Z_i^2\sim\chi^2(n).$$
故所服从的分布是自由度为 $n$ 的卡方分布 $\chi^2(n)$。

形式化约定：样本空间 `Fin n → ℝ` 配以独立正态乘积测度
`normalSampleMeasure n μ σ`；卡方分布用 `gammaMeasure (n/2) (1/2)` 严格定义。
命题断言该统计量的推前测度等于 `chiSquare n`。
-/

/-- 来自 $N(\mu,\sigma^2)$ 总体、容量为 `n` 的独立样本的联合分布。 -/
noncomputable def normalSampleMeasure
    (n : ℕ) (μ σ : ℝ) : Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n =>
    ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)

/-- 样本均值 $\bar X$。 -/
noncomputable def sampleMean (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i

/-- 无偏样本方差 $S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (X i - sampleMean n X) ^ 2

/-- 2-9 中的统计量
$\frac{n(\bar X-\mu)^2}{\sigma^2}+\frac{(n-1)S^2}{\sigma^2}$。 -/
noncomputable def stat29 (n : ℕ) (μ σ : ℝ) (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (sampleMean n X - μ) ^ 2 / σ ^ 2 +
    ((n : ℝ) - 1) * sampleVariance n X / σ ^ 2

/-- 自由度为 `df` 的卡方分布 $\chi^2(\mathrm{df})$。 -/
noncomputable def chiSquare (df : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((df : ℝ) / 2) (1 / 2)

end

end awesome_exams.ma212.final.y2022_fall.p2_9
