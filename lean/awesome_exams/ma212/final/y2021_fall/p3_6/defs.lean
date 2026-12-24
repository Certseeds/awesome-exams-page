module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-6 的给定对象

原题面：用两种方法 (A 和 B) 测定冰自 $-72$ 度转变为 $0$ 度的水的融化热
（以 $\mathrm{Cal/g}$ 计）。测得的样本均值和样本方差如下：
A 方法：$n_1=10$，$\bar x_1=60$，
$S_1^2=\frac19\sum_{i=1}^{10}(x_i-\bar x_1)^2=3$；
B 方法：$n_2=15$，$\bar y_2=70$，
$S_2^2=\frac1{14}\sum_{i=1}^{15}(y_i-\bar y_2)^2=2$。
假设 A 方法数据服从 $N(\mu_1,\sigma_1^2)$，B 方法数据服从
$N(\mu_2,\sigma_2^2)$，两样本相互独立，$\mu_1,\mu_2,\sigma_1^2,\sigma_2^2$ 均未知。
问：是否可以认为 A、B 两种方法的总体方差有显著差异？请给出该假设检验
问题的检验方法与计算过程（显著性水平 $\alpha=0.05$，分位点见试卷最后附表）。

独立核算与建模约定：
检验 $H_0:\sigma_1^2=\sigma_2^2$ vs $H_1:\sigma_1^2\ne\sigma_2^2$。取
$F=S_1^2/S_2^2$；在 $H_0$ 与两独立正态样本下
$F\sim F(n_1-1,n_2-1)=F(9,14)$。观测值
$F=3/2=1.5$。记 $q_{\mathrm{low}},q_{\mathrm{high}}$ 为精确分位数
$\operatorname{cdf}_{F(9,14)}(q_{\mathrm{low}})=\alpha/2=1/40$、
$\operatorname{cdf}_{F(9,14)}(q_{\mathrm{high}})=1-\alpha/2=39/40$；
双侧拒绝域为 $F\le q_{\mathrm{low}}$ 或 $F\ge q_{\mathrm{high}}$。
附表近似值 $q_{\mathrm{low}}\approx0.2633$、$q_{\mathrm{high}}\approx3.2093$
仅用于核算近似结论：$0.2633<1.5<3.2093$，故不拒绝 $H_0$，
不能认为两种方法的总体方差有显著差异。

建模约定：
- `fMeasure d1 d2` 是按显式密度定义的自由度 $(d_1,d_2)$ 的 $F$ 分布测度；
- `IsTwoNormalSamples` 描述两样本独立且分别服从 $N(\mu_1,\sigma_1^2)$、
  $N(\mu_2,\sigma_2^2)$（样本内及两样本间相互独立）；
- `HasFStatisticLaw` 是标准抽样分布前提：在两独立正态样本下
  $(S_1^2/\sigma_1^2)/(S_2^2/\sigma_2^2)\sim F(n_1-1,n_2-1)$，为明确可满足的统计模型前提；
- `IsQuantile μ p q := cdf μ q = p` 与
  `cdfQuantile μ p := sInf {x | p ≤ cdf μ x}` 给出精确分位数定义；
  附表四位小数仅作近似注释。
-/

/-- 正态总体方差 $\sigma^2$ 对应的非负实数参数。 -/
noncomputable def normalVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- 容量为 $n$ 的样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, X i ω) / (n : ℝ)

/-- 容量为 $n$ 的无偏样本方差
$S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2) / ((n : ℝ) - 1)

/-- 把两个样本合并为一个以 `Sum` 索引的族，用于表达整体独立性。 -/
def joint36 {n1 n2 : ℕ} {Ω : Type*}
    (X : Fin n1 → Ω → ℝ) (Y : Fin n2 → Ω → ℝ) :
    (Fin n1 ⊕ Fin n2) → Ω → ℝ :=
  fun i ω => match i with
    | Sum.inl j => X j ω
    | Sum.inr j => Y j ω

/-- 两独立正态样本模型：
$X_1,\ldots,X_{n_1}\overset{\mathrm{i.i.d.}}{\sim}N(\mu_1,\sigma_1^2)$，
$Y_1,\ldots,Y_{n_2}\overset{\mathrm{i.i.d.}}{\sim}N(\mu_2,\sigma_2^2)$，
且两样本相互独立。 -/
structure IsTwoNormalSamples (n1 n2 : ℕ) (μ1 μ2 σ1 σ2 : ℝ)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n1 → Ω → ℝ) (Y : Fin n2 → Ω → ℝ) : Prop where
  indep : iIndepFun (joint36 X Y) P
  normalX : ∀ i : Fin n1, HasLaw (X i)
    (gaussianReal μ1 (normalVariance σ1)) P
  normalY : ∀ j : Fin n2, HasLaw (Y j)
    (gaussianReal μ2 (normalVariance σ2)) P

/-- 自由度 $(d_1,d_2)$ 的 $F$ 分布显式密度函数：
$$\frac{\Gamma((d_1+d_2)/2)}
{\Gamma(d_1/2)\Gamma(d_2/2)}
\left(\frac{d_1}{d_2}\right)^{d_1/2}
x^{d_1/2-1}
\left(1+\frac{d_1}{d_2}x\right)^{-(d_1+d_2)/2}
\quad(x>0).$$ -/
noncomputable def fPDFReal (d1 d2 x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma ((d1 + d2) / 2) /
        (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2)) *
        (d1 / d2) ^ (d1 / 2) * x ^ (d1 / 2 - 1) *
        (1 + (d1 / d2) * x) ^ (-(d1 + d2) / 2)
  else 0

/-- 自由度 $(d_1,d_2)$ 的 $F$ 分布测度（显式密度定义）。 -/
noncomputable def fMeasure (d1 d2 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (fPDFReal d1 d2 x))

/-- 两独立样本方差比统计量 $F=S_1^2/S_2^2$。 -/
noncomputable def fStatistic36 (s1sq s2sq : ℝ) : ℝ :=
  s1sq / s2sq

/-- 两独立样本方差比枢轴统计量
$\frac{S_1^2/\sigma_1^2}{S_2^2/\sigma_2^2}$。 -/
noncomputable def fPivot36 (σ1 σ2 : ℝ) {n1 n2 : ℕ} {Ω : Type*}
    (X : Fin n1 → Ω → ℝ) (Y : Fin n2 → Ω → ℝ) (ω : Ω) : ℝ :=
  (sampleVariance X ω / σ1 ^ 2) / (sampleVariance Y ω / σ2 ^ 2)

/-- 标准抽样分布前提：在两独立正态样本下
$\frac{S_1^2/\sigma_1^2}{S_2^2/\sigma_2^2}\sim F(n_1-1,n_2-1)$。 -/
def HasFStatisticLaw (n1 n2 : ℕ) (σ1 σ2 : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n1 → Ω → ℝ) (Y : Fin n2 → Ω → ℝ) : Prop :=
  HasLaw (fPivot36 σ1 σ2 X Y)
    (fMeasure ((n1 : ℝ) - 1) ((n2 : ℝ) - 1)) P

/-- 精确分位数谓词：$q$ 满足 $\operatorname{cdf}_\mu(q)=p$。 -/
def IsQuantile (μ : Measure ℝ) (p q : ℝ) : Prop :=
  ProbabilityTheory.cdf μ q = p

/-- 由 $\inf$ 定义（下侧）$p$-分位数函数
$q=\inf\{x\mid p\le \operatorname{cdf}_\mu(x)\}$。 -/
noncomputable def cdfQuantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {x : ℝ | p ≤ ProbabilityTheory.cdf μ x}

/-- 显著性水平 $\alpha=0.05=1/20$。 -/
noncomputable def alpha36 : ℝ := 1 / 20

/-- 原假设 $H_0:\sigma_1^2=\sigma_2^2$。 -/
def H0VarianceEquality36 (σ1 σ2 : ℝ) : Prop :=
  σ1 ^ 2 = σ2 ^ 2

/-- 备择假设 $H_1:\sigma_1^2\ne\sigma_2^2$。 -/
def H1VarianceInequality36 (σ1 σ2 : ℝ) : Prop :=
  σ1 ^ 2 ≠ σ2 ^ 2

/-- 双侧 $F$ 检验拒绝规则：
$F\le q_{\mathrm{low}}$ 或 $F\ge q_{\mathrm{high}}$。 -/
def fTestRejectsTwoSided (stat qLow qHigh : ℝ) : Prop :=
  stat ≤ qLow ∨ qHigh ≤ stat

/-- 双侧 $F$ 检验不拒绝规则：
$q_{\mathrm{low}}<F<q_{\mathrm{high}}$。 -/
def fTestNotRejectTwoSided (stat qLow qHigh : ℝ) : Prop :=
  qLow < stat ∧ stat < qHigh

end

end awesome_exams.ma212.final.y2021_fall.p3_6
