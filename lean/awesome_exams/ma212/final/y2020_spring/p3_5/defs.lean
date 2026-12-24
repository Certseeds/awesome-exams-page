module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_5

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- 自由度为 $\nu$ 的 Student $t$ 分布的显式密度：
$$
f_{t(\nu)}(x)=\frac{\Gamma((\nu+1)/2)}{\sqrt{\nu\pi}\,\Gamma(\nu/2)}
\left(1+\frac{x^2}{\nu}\right)^{-(\nu+1)/2}.
$$ -/
noncomputable def studentTDensity35 (ν : ℕ) (x : ℝ) : ℝ :=
  Real.Gamma (((ν : ℝ) + 1) / 2) /
    (Real.sqrt ((ν : ℝ) * Real.pi) * Real.Gamma ((ν : ℝ) / 2)) *
    Real.rpow (1 + x ^ 2 / (ν : ℝ)) (-(((ν : ℝ) + 1) / 2))

/-- 自由度 $\nu$ 的 Student $t$ 分布测度（显式密度对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def studentTMeasure35 (ν : ℕ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (studentTDensity35 ν x))

/-- 自由度为 $\nu$ 的 $\chi^2$ 分布的显式密度：
$$
f_{\chi^2(\nu)}(x)=\frac{1}{2^{\nu/2}\Gamma(\nu/2)}
x^{\nu/2-1}e^{-x/2}\mathbf 1_{x>0}.
$$ -/
noncomputable def chiSquareDensity35 (ν : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.rpow x ((ν : ℝ) / 2 - 1) * Real.exp (-x / 2) /
      (Real.rpow 2 ((ν : ℝ) / 2) * Real.Gamma ((ν : ℝ) / 2))
  else 0

/-- 自由度 $\nu$ 的 $\chi^2$ 分布测度（显式密度对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def chiSquareMeasure35 (ν : ℕ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (chiSquareDensity35 ν x))

/-- 精确下分位数的定义：`q` 为概率测度 `μ` 的下 `p` 分位数，当且仅当
`μ.real (Iic q) = p`，且 `q` 是所有满足 `μ.real (Iic y) ≥ p` 的点 `y` 中最小者。 -/
def IsQuantile (μ : Measure ℝ) (p q : ℝ) : Prop :=
  μ.real (Set.Iic q) = p ∧ ∀ y : ℝ, p ≤ μ.real (Set.Iic y) → q ≤ y

/-- `q` 是 $t(15)$ 的精确 $0.975$ 下分位数（即双侧 0.95 的临界点）。 -/
def IsT15Quantile975 (q : ℝ) : Prop :=
  IsQuantile (studentTMeasure35 15) (39 / 40) q

/-- `q` 是 $\chi^2(15)$ 的精确 $0.95$ 下分位数（即上侧 $\alpha=0.05$ 的临界点）。 -/
def IsChiSquare15Quantile95 (q : ℝ) : Prop :=
  IsQuantile (chiSquareMeasure35 15) (19 / 20) q

/-- 容量为 $n$、来自 $N(\mu,\sigma^2)$（方差以实数 `σ2>0` 给出）的
独立同分布正态样本的乘积测度。 -/
noncomputable def normalSample35 (n : ℕ) (μ σ2 : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal μ (Real.toNNReal σ2))

/-- 样本均值 $\bar X=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean35 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 样本方差 $S^2=\frac{1}{n-1}\sum_{i=1}^n(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance35 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, (x i - sampleMean35 n x) ^ 2

/-- 枢轴量 $T=\frac{\bar X-\mu}{S/\sqrt n}$。 -/
noncomputable def studentPivot35 (n : ℕ) (μ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (sampleMean35 n x - μ) / Real.sqrt (sampleVariance35 n x / (n : ℝ))

/-- 方差枢轴量 $\chi^2=\frac{(n-1)S^2}{\sigma^2}$。 -/
noncomputable def chiSquarePivot35 (n : ℕ) (σ2 : ℝ) (x : Fin n → ℝ) : ℝ :=
  (((n : ℝ) - 1) * sampleVariance35 n x) / σ2

/-- 标准抽样分布前提（对学生 $t$ 枢轴量）：在独立同分布正态样本下，
$T=(\bar X-\mu)/(S/\sqrt n)$ 的分布等于自由度为 $n-1$ 的 Student $t$ 分布。
该命题对任意 $\mu\in\mathbb R,\ \sigma^2>0$ 成立，是真实且可满足的标准抽样定理，
而非对本题结论的假设。 -/
def StudentTPivotHasLaw35 (n : ℕ) (μ σ2 : ℝ) : Prop :=
  (normalSample35 n μ σ2).map (studentPivot35 n μ) = studentTMeasure35 (n - 1)

/-- 标准抽样分布前提（对 $\chi^2$ 枢轴量）：在独立同分布 $N(\mu,\sigma^2)$
样本下，$(n-1)S^2/\sigma^2$ 的分布等于自由度为 $n-1$ 的 $\chi^2$ 分布。
该命题对任意 $\mu\in\mathbb R,\ \sigma^2>0$ 成立，是真实且可满足的标准抽样定理，
而非对本题结论的假设。 -/
def ChiSquarePivotHasLaw35 (n : ℕ) (μ σ2 : ℝ) : Prop :=
  (normalSample35 n μ σ2).map (chiSquarePivot35 n σ2) = chiSquareMeasure35 (n - 1)

/-- 双侧闭置信区间集合：
$[\bar x-q\,s/\sqrt n,\ \bar x+q\,s/\sqrt n]=\{\mu : |\mu-\bar x|\le q\,s/\sqrt n\}$，
其中 $q$ 为枢轴分布的临界分位数。 -/
noncomputable def confidenceInterval35 (n : ℕ) (xbar s q : ℝ) : Set ℝ :=
  {μ : ℝ | |μ - xbar| ≤ q * s / Real.sqrt (n : ℝ)}

/-- 第 3-5 题给定的样本容量 $n=16$。 -/
abbrev sampleSize35 : ℕ := 16

/-- 第 3-5 题给定的样本均值 $\bar x=10$。 -/
noncomputable def xbar35 : ℝ := 10

/-- 第 3-5 题给定的样本方差 $s^2=0.16$。 -/
noncomputable def sampleVar35 : ℝ := 16 / 100

/-- 原假设 $H_0:\sigma^2\le 0.1$。 -/
def H0Variance35 (σ2 : ℝ) : Prop :=
  σ2 ≤ 1 / 10

/-- 方差的单侧（上侧）检验统计量
$\chi^2=\frac{(n-1)S^2}{\sigma_0^2}$，其中 $\sigma_0^2=0.1$。 -/
noncomputable def chiSquareStat35 (x : Fin 16 → ℝ) : ℝ :=
  ((16 : ℝ) - 1) * sampleVariance35 16 x / (1 / 10)

/-- 由给定样本方差 $s^2=0.16$ 算出的检验统计量数值。 -/
noncomputable def observedChiSquare35 : ℝ :=
  ((sampleSize35 : ℝ) - 1) * sampleVar35 / (1 / 10)

/-- 基于样本的上侧拒绝规则：若精确临界分位数小于检验统计量，则拒绝 $H_0$。 -/
def rejectVarianceUpper35 (q : ℝ) (x : Fin 16 → ℝ) : Prop :=
  q < chiSquareStat35 x

/-- 基于样本方差数值的上侧拒绝规则。 -/
def rejectVarianceUpperFromVar35 (q s2 : ℝ) : Prop :=
  q < ((16 : ℝ) - 1) * s2 / (1 / 10)

end

end awesome_exams.ma212.final.y2020_spring.p3_5
