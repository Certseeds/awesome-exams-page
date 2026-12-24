module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_3

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-3 的给定对象

原题面：设 $X_1,X_2,\cdots,X_n$ 是来自总体 $X\sim N(\mu,\sigma^2)$
的独立样本，$\bar X$ 是样本均值，则（选项见命题文件）。

建模约定：
- `v : ℝ≥0` 表示总体方差 $\sigma^2$；
- `sampleLaw n μ v` 是独立样本向量 $(X_1,\dots,X_n)$ 的联合分布，
  用乘积测度 `Measure.pi` 取 $n$ 个同分布 `gaussianReal μ v`，
  从而精确编码“独立同分布”；
- `sampleMean n ω = (1/n)∑_{i} ω i` 是样本均值作为样本空间
  `Fin n → ℝ` 上的函数。
- 期望 `∫` 与方差 `ProbabilityTheory.variance` 均按该乘积测度定义。
-/

/-- 容量为 `n`、来自 `N(μ, v)` 的独立样本向量 `(X₁,…,Xₙ)` 的联合分布。 -/
noncomputable def sampleLaw (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)

/-- 样本均值 $\bar X=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean (n : ℕ) (ω : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ω i

end

end awesome_exams.ma212.final.y2019_spring.p1_3
