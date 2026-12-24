module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-5 的给定对象

原题面：车间生产滚珠的直径服从正态分布。从车间生产的产品中随机取出 9 个，
得样本均值为 $\bar X=15.3$，样本方差为 $S^2=0.36$。
a) 求总体方差 $\sigma^2$ 的 0.95 双侧置信区间。
b) 在显著性水平为 0.05 下判断是否可以认为该车间生产滚珠直径均值 $\mu$ 是 15。
（分位点见试卷最后附表）

独立核算（数值部分供参考）：
a) $n=9$，$n-1=8$，$(n-1)S^2=8\times0.36=2.88$。若记
$q_{0.025}$、$q_{0.975}$ 分别为 $\chi^2(8)$ 分布的精确下侧分位数
（即 $\mathrm{cdf}(q_{0.025})=0.025$、$\mathrm{cdf}(q_{0.975})=0.975$），
则 $\sigma^2$ 的 0.95 双侧置信区间为
$$\left(\frac{2.88}{q_{0.975}},\frac{2.88}{q_{0.025}}\right).$$
附表近似值 $q_{0.025}\approx2.1797$、$q_{0.975}\approx17.5345$，
于是近似区间为 $(0.1642,1.3213)$。
b) 检验 $H_0:\mu=15$ vs $H_1:\mu\ne15$，统计量
$t=(15.3-15)/\sqrt{0.36/9}=0.3/0.2=3/2$。自由度 $n-1=8$；
精确双侧临界值 $q_{0.975}^{(t)}$ 满足
$\mathrm{cdf}_{t(8)}(q_{0.975}^{(t)})=0.975$，附表近似值 $2.3060$。
因 $3/2<2.3060$（按精确分位数为 $3/2<q_{0.975}^{(t)}$），不拒绝 $H_0$，
可以认为 $\mu=15$。

建模约定：
- `chiSquareMeasure k` 是 $\chi^2(k)$ 分布测度（即 $\Gamma(k/2,1/2)$ 测度）；
- `studentTMeasure ν` 是按显式密度定义的自由度为 $\nu$ 的 $t$ 分布测度；
- `IsNormalSample` 描述独立同分布于 $N(\mu,\sigma^2)$ 的容量 $n$ 样本；
- `IsQuantile μ p q := cdf μ q = p` 是精确分位数定义，
  `cdfQuantile μ p := sInf {x | p ≤ cdf μ x}` 是由 $\inf$ 定义的分位数函数；
  附表四位小数值仅作注释中的近似，不参与命题定义。
- `HasChiSquarePivot` 与 `HasStudentTPivot` 是标准抽样分布前提
  （正态总体下枢轴统计量分别服从 $\chi^2(n-1)$ 与 $t(n-1)$），
  它们是明确可满足的统计模型前提，而非待证结论。
-/

/-- 正态总体方差 $\sigma^2$ 对应的非负实数参数。 -/
noncomputable def normalVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- $\chi^2(k)$ 分布测度：形状 $k/2$、速率 $1/2$ 的 Gamma 测度。 -/
noncomputable def chiSquareMeasure (k : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((k : ℝ) / 2) (1 / 2)

/-- 自由度 $\nu>0$ 的学生 $t$ 分布密度函数
$$\frac{\Gamma((\nu+1)/2)}{\sqrt{\nu\pi}\,\Gamma(\nu/2)}
\left(1+\frac{x^2}{\nu}\right)^{-(\nu+1)/2}.$$ -/
noncomputable def studentTPDFReal (ν x : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) /
      (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
    (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2)

/-- 自由度 $\nu$ 的学生 $t$ 分布测度（显式密度定义）。 -/
noncomputable def studentTMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (studentTPDFReal ν x))

/-- 容量为 $n$ 的样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, X i ω) / (n : ℝ)

/-- 容量为 $n$ 的无偏样本方差
$S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2) / ((n : ℝ) - 1)

/-- 正态样本模型：$X_1,\ldots,X_n$ 独立且均服从 $N(\mu,\sigma^2)$。 -/
structure IsNormalSample (n : ℕ) (μ σ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop where
  indep : iIndepFun X P
  normal : ∀ i : Fin n, HasLaw (X i)
    (gaussianReal μ (normalVariance σ)) P

/-- 方差枢轴统计量 $\frac{(n-1)S^2}{\sigma^2}$。 -/
noncomputable def chiSquarePivot (n : ℕ) (σ : ℝ) {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1) * sampleVariance X ω / σ ^ 2

/-- 标准抽样分布前提：在正态总体下 $\frac{(n-1)S^2}{\sigma^2}\sim\chi^2(n-1)$。 -/
def HasChiSquarePivot (n : ℕ) (σ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop :=
  HasLaw (chiSquarePivot n σ X) (chiSquareMeasure (n - 1)) P

/-- 由样本与该样本均值、样本方差计算单样本 $t$ 统计量
$\frac{\bar X-\mu_0}{\sqrt{S^2/n}}$。 -/
noncomputable def tStatistic35 (n : ℕ) (μ0 xbar s2 : ℝ) : ℝ :=
  (xbar - μ0) / Real.sqrt (s2 / (n : ℝ))

/-- 由随机样本计算的单样本 $t$ 统计量
$\frac{\bar X-\mu}{\sqrt{S^2/n}}$。 -/
noncomputable def sampleTStatistic (n : ℕ) (μ0 : ℝ) {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (sampleMean X ω - μ0) / Real.sqrt (sampleVariance X ω / (n : ℝ))

/-- 标准抽样分布前提：在正态总体下单样本 $t$ 统计量服从 $t(n-1)$。 -/
def HasStudentTPivot (n : ℕ) (μ0 : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop :=
  HasLaw (sampleTStatistic n μ0 X) (studentTMeasure ((n : ℝ) - 1)) P

/-- 精确分位数谓词：$q$ 满足 $\operatorname{cdf}_\mu(q)=p$。 -/
def IsQuantile (μ : Measure ℝ) (p q : ℝ) : Prop :=
  ProbabilityTheory.cdf μ q = p

/-- 由 $\inf$ 定义（下侧）$p$-分位数函数
$q=\inf\{x\mid p\le \operatorname{cdf}_\mu(x)\}$。 -/
noncomputable def cdfQuantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {x : ℝ | p ≤ ProbabilityTheory.cdf μ x}

/-- 由 $\chi^2(n-1)$ 的精确分位数构造的 $\sigma^2$ 双侧置信区间：
$q_{\mathrm{low}}$ 满足 $\operatorname{cdf}(q_{\mathrm{low}})=\alpha/2$，
$q_{\mathrm{high}}$ 满足 $\operatorname{cdf}(q_{\mathrm{high}})=1-\alpha/2$，
区间为 $\left(\frac{(n-1)S^2}{q_{\mathrm{high}}},
\frac{(n-1)S^2}{q_{\mathrm{low}}}\right)$。 -/
noncomputable def varianceConfidenceInterval
    (n : ℕ) (s2 qLow qHigh : ℝ) : ℝ × ℝ :=
  (((n : ℝ) - 1) * s2 / qHigh, ((n : ℝ) - 1) * s2 / qLow)

/-- 由随机样本形成的置信区间覆盖真实总体方差 $\sigma^2$ 的事件。 -/
def VarianceCovered {Ω : Type*} (n : ℕ) (σ : ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) (qLow qHigh : ℝ) : Prop :=
  (varianceConfidenceInterval n (sampleVariance X ω) qLow qHigh).1 ≤ σ ^ 2 ∧
    σ ^ 2 ≤ (varianceConfidenceInterval n (sampleVariance X ω) qLow qHigh).2

/-- 显著性水平 $\alpha=0.05=1/20$。 -/
noncomputable def alpha35 : ℝ := 1 / 20

/-- 原假设 $H_0:\mu=15$。 -/
def H0Mean35 (μ : ℝ) : Prop :=
  μ = 15

/-- 备择假设 $H_1:\mu\ne15$。 -/
def H1Mean35 (μ : ℝ) : Prop :=
  μ ≠ 15

/-- 双侧 $t$ 检验拒绝规则：$|t|\ge q_{\mathrm{crit}}$。 -/
def tTestRejectsTwoSided (stat crit : ℝ) : Prop :=
  crit ≤ |stat|

/-- 双侧 $t$ 检验不拒绝规则：$|t|<q_{\mathrm{crit}}$。 -/
def tTestNotRejectTwoSided (stat crit : ℝ) : Prop :=
  |stat| < crit

end

end awesome_exams.ma212.final.y2021_fall.p3_5
