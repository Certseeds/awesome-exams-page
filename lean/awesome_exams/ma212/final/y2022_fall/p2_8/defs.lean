module

public import Mathlib.Probability.Distributions.Binomial

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_8

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-8 的给定概念

原题面：设 $X_1,X_2,\cdots,X_n$ 为二项分布总体 $X\sim b(6,p)$ 的一个样本，
若 $\bar X-kS^2$ 为参数 $6p^2$ 的一个无偏估计，则
$k=\underline{\quad\quad\quad}$。

独立计算：对 $X\sim b(6,p)$，$E[X]=6p$，$D[X]=6p(1-p)$。
对容量为 $n\ge2$ 的样本，$\bar X$ 的期望为 $6p$，无偏样本方差
$S^2=\frac{1}{n-1}\sum_{i=1}^n(X_i-\bar X)^2$ 的期望为 $6p(1-p)$。
于是
$$E[\bar X-kS^2]=6p-6kp(1-p).$$
令其等于 $6p^2$，当 $0<p<1$ 时等价于
$$1-k(1-p)=p\iff (1-k)(1-p)=0\iff k=1.$$
故答案为 $k=1$。

形式化约定：二项分布取 Mathlib 的 `ProbabilityTheory.binomial 6 p`
并映入 $\mathbb R$；样本空间为 `Fin n → ℝ`，配以独立乘积测度
`binomialSampleMeasure n p`；样本方差按无偏定义（分母 $n-1$）。
-/

/-- 二项分布参数 $p\in[0,1]$ 的类型。 -/
abbrev BinomialParam : Type := Set.Icc (0 : ℝ) 1

/-- 来自 $b(6,p)$ 总体、容量为 `n` 的独立样本的联合分布。 -/
noncomputable def binomialSampleMeasure
    (n : ℕ) (p : BinomialParam) : Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n =>
    (ProbabilityTheory.binomial 6 p).map (Nat.cast : ℕ → ℝ))

/-- 样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i

/-- 无偏样本方差 $S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (X i - sampleMean n X) ^ 2

end

end awesome_exams.ma212.final.y2022_fall.p2_8
