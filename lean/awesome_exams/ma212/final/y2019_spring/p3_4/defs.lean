module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-4 的给定对象

原题面：设总体 $X\sim N(\mu,\sigma^2)$，$\mu,\sigma^2$ 均未知，
$X_1,X_2,\cdots,X_n$ 为 $X$ 的样本，$\bar X,S^2$ 分别为样本均值、
样本方差。给定置信水平 $1-\alpha$，试导出：
(A) $\mu$ 的置信水平为 $1-\alpha$ 的单侧置信下限；
(B) $\sigma^2$ 的置信水平为 $1-\alpha$ 的单侧置信上限。

建模约定（完整样本模型与抽样分布）：
- `normalSampleLaw n μ v` 是独立同分布样本
  $X_1,\dots,X_n\stackrel{\mathrm{iid}}{\sim}N(\mu,v)$（`v : ℝ≥0`
  即方差 $\sigma^2$）的联合分布，用乘积测度 `Measure.pi` 严格定义；
- `sampleMean34 n x`、`sampleVar34 n x`、`sampleSd34 n x` 分别是
  样本均值 $\bar X=\frac1n\sum_i X_i$、无偏样本方差
  $S^2=\frac1{n-1}\sum_i(X_i-\bar X)^2$ 和样本标准差 $S=\sqrt{S^2}$；
- 枢轴量：
  - `meanPivot n μ x = (sampleMean34 n x - μ) / (sampleSd34 n x / √n)`
    （即 $T=(\bar X-\mu)/(S/\sqrt n)$）；
  - `varPivot n v x = (n-1)·sampleVar34 n x / v`
    （即 $W=(n-1)S^2/\sigma^2$，`v` 为总体方差 $\sigma^2$）；
- 自由度 `ν` 的 $t$ 分布用显式密度测度 `tMeasure ν` 定义：
  $$f_\nu(t)=\frac{\Gamma((\nu+1)/2)}
    {\sqrt{\nu\pi}\,\Gamma(\nu/2)}
    \left(1+\frac{t^2}{\nu}\right)^{-(\nu+1)/2};$$
- 自由度 `ν` 的 $\chi^2$ 分布用 `chiSqMeasure ν = gammaMeasure (ν/2) (1/2)`
  严格定义；
- 分位数约定（与同卷 3-6 注一致）：
  `IsTLowerQuantile ν p c` 定义 $P\{t(\nu)\le c\}=p$；
  `IsChiSqLowerQuantile ν α d` 定义 $d>0$ 且
  $P\{\chi^2(\nu)<d\}=\alpha$；
- 两个标准抽样分布结论均由 `awesome_exams.ma212.sampling`
  在 `solution.lean` 中无条件证明（无需外部前提假设）；
- `lowerConfLimitMean n x c = sampleMean34 n x - c·sampleSd34 n x/√n`
  是 (A) 的单侧置信下限公式；
- `upperConfLimitVar n x d = (n-1)·sampleVar34 n x/d`
  是 (B) 的单侧置信上限公式。
-/

/-- 来自 $N(\mu,v)$（`v` 为方差 $\sigma^2$）的容量 `n` 独立样本
$X_1,\dots,X_n$ 的联合分布（乘积测度）。 -/
noncomputable def normalSampleLaw
    (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal μ v)

/-- 样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 样本方差 $S^2=\frac1{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVar34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) *
    ∑ i : Fin n, (x i - sampleMean34 n x) ^ 2

/-- 样本标准差 $S=\sqrt{S^2}$。 -/
noncomputable def sampleSd34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (sampleVar34 n x)

/-- 均值枢轴量 $T=(\bar X-\mu)/(S/\sqrt n)$。 -/
noncomputable def meanPivot
    (n : ℕ) (μ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (sampleMean34 n x - μ) / (sampleSd34 n x / Real.sqrt (n : ℝ))

/-- 方差枢轴量 $W=(n-1)S^2/\sigma^2$（`v` 为总体方差 $\sigma^2$）。 -/
noncomputable def varPivot
    (n : ℕ) (v : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1) * sampleVar34 n x / (v : ℝ)

/-- 自由度 `ν` 的 $t$ 分布密度函数。 -/
noncomputable def tPDF (ν x : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) /
      (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
    Real.rpow (1 + x ^ 2 / ν) (-(ν + 1) / 2)

/-- 自由度 `ν` 的 $t$ 分布测度（由显式密度定义）。 -/
noncomputable def tMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tPDF ν x))

/-- 自由度 `ν` 的 $\chi^2$ 分布测度：`gammaMeasure (ν/2) (1/2)`。 -/
noncomputable def chiSqMeasure (ν : ℝ) : Measure ℝ :=
  gammaMeasure (ν / 2) (1 / 2)

/-- `c` 是自由度为 `ν` 的 $t$ 分布的下尾分位数（$P(t\le c)=p$）。 -/
def IsTLowerQuantile (ν p c : ℝ) : Prop :=
  (tMeasure ν).real (Set.Iic c) = p

/-- `d` 是自由度为 `ν` 的 $\chi^2$ 分布的下尾 $\alpha$ 分位数
（$d>0$ 且 $P(\chi^2<d)=\alpha$）。 -/
def IsChiSqLowerQuantile (ν α d : ℝ) : Prop :=
  0 < d ∧ (chiSqMeasure ν).real (Set.Iio d) = α

/-- $\mu$ 的置信水平 $1-\alpha$ 的单侧置信下限公式
$\bar X-c\,S/\sqrt n$。 -/
noncomputable def lowerConfLimitMean
    (n : ℕ) (x : Fin n → ℝ) (c : ℝ) : ℝ :=
  sampleMean34 n x - c * sampleSd34 n x / Real.sqrt (n : ℝ)

/-- $\sigma^2$ 的置信水平 $1-\alpha$ 的单侧置信上限公式
$(n-1)S^2/d$。 -/
noncomputable def upperConfLimitVar
    (n : ℕ) (x : Fin n → ℝ) (d : ℝ) : ℝ :=
  ((n : ℝ) - 1) * sampleVar34 n x / d

end

end awesome_exams.ma212.final.y2019_spring.p3_4
