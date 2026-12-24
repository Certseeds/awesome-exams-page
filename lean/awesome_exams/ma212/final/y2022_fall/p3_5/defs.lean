module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_5

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-5 的给定概念

原题面：假设人体身高服从正态分布，今抽测甲、乙两地区 18 岁~25 岁女青年
身高的数据如下：甲地区抽取 $10$ 名，样本均值 $1.64$ m，样本标准差 $0.2$ m；
乙地区抽取 $10$ 名，样本均值 $1.62$ m，样本标准差 $0.4$ m。
(1) 求两正态总体方差比的置信水平为 $95\%$ 的置信区间；
(2) 假设甲地区和乙地区女青年身高的方差相等且未知，求两正态总体均值差的
置信水平为 $95\%$ 的置信区间。

附表给出 $F_{0.975}(9,9)=4.03$，$t_{0.975}(18)=2.10$。

独立计算：
- (1) 取 $n_1=n_2=10$，$s_1^2=0.04,\ s_2^2=0.16$，故 $s_1^2/s_2^2=1/4$。
  在双样本独立正态抽样模型下，枢轴量 $\frac{S_1^2/\sigma_1^2}{S_2^2/\sigma_2^2}\sim F(9,9)$。
  设 $q_{0.025},q_{0.975}$ 分别为 $F(9,9)$ 的精确 $0.025,0.975$ 分位数；
  由 $F(9,9)$ 的倒数对称性 $q_{0.025}q_{0.975}=1$。于是
  $$95\%\text{ 置信区间为}\quad
  \left(\frac{s_1^2/s_2^2}{q_{0.975}},
        \frac{s_1^2/s_2^2}{q_{0.025}}\right)
  =\left(\frac{1}{4q_{0.975}},\ \frac{q_{0.975}}4\right),$$
  其随机覆盖概率精确等于 $19/20$。
  结合附表真实误差界 $|q_{0.975}-4.03|\le 0.01$（真值约 $4.026$），
  观测区间端点落在 $[0.0618,0.0622]$ 与 $[1.005,1.010]$ 内（附表近似值约 $(0.0620,1.0075)$）。
- (2) 方差相等但未知，合并样本方差
  $$s_p^2=\frac{(n_1-1)s_1^2+(n_2-1)s_2^2}{n_1+n_2-2}
  =\frac{9(0.04)+9(0.16)}{18}=0.1.$$
  在等方差双样本独立正态抽样模型下，枢轴量
  $\frac{\bar X-\bar Y-(\mu_1-\mu_2)}{S_p\sqrt{1/n_1+1/n_2}}\sim t(18)$，标准误
  $s_p\sqrt{1/10+1/10}=\sqrt{0.1\cdot 0.2}=\sqrt{1/50}$，$\bar x-\bar y=1.64-1.62=1/50$。
  故 95% 置信区间为
  $$(1/50-q_{0.975}(18)\sqrt{1/50},\ 1/50+q_{0.975}(18)\sqrt{1/50}),$$
  其随机覆盖概率精确等于 $19/20$。
  结合附表真实误差界 $|q_{0.975}(18)-2.10|\le 0.01$（真值约 $2.1009$），
  观测区间端点落在 $[-0.279,-0.275]$ 与 $[0.315,0.319]$ 内（附表近似值约 $(-0.277,0.317)$）。

形式化约定：Mathlib 未提供 $t$ 分布与 $F$ 分布，故用显式密度严格定义
`studentT`、`fisherF`；`IsQuantile μ q p` 表示 `cdf μ q = p`；
以 `twoNormalSample` 表示两组独立正态样本的乘积测度，
`HasVarianceRatioPivotLaw` 与 `HasPooledMeanDiffPivotLaw` 分别表示标准
$F(n_1-1,n_2-1)$ 与 $t(n_1+n_2-2)$ 枢轴分布前提。
-/

/-- 自由度为 `ν` 的 $t$ 分布密度函数。 -/
noncomputable def studentTPDF (ν : ℕ) (x : ℝ) : ℝ :=
  Real.Gamma (((ν : ℝ) + 1) / 2) /
      (Real.sqrt ((ν : ℝ) * Real.pi) * Real.Gamma ((ν : ℝ) / 2)) *
    Real.rpow (1 + x ^ 2 / (ν : ℝ)) (-(((ν : ℝ) + 1) / 2))

/-- 自由度为 `ν` 的 $t$ 分布测度。 -/
noncomputable def studentT (ν : ℕ) : Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (studentTPDF ν x))

/-- 自由度为 `(d1,d2)` 的 $F$ 分布密度函数。 -/
noncomputable def fisherFPDF (d1 d2 : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma (((d1 : ℝ) + (d2 : ℝ)) / 2) /
        (Real.Gamma ((d1 : ℝ) / 2) * Real.Gamma ((d2 : ℝ) / 2)) *
      Real.rpow ((d1 : ℝ) / (d2 : ℝ)) ((d1 : ℝ) / 2) *
      Real.rpow x ((d1 : ℝ) / 2 - 1) *
      Real.rpow (1 + ((d1 : ℝ) / (d2 : ℝ)) * x)
        (-((d1 : ℝ) + (d2 : ℝ)) / 2)
  else 0

/-- 自由度为 `(d1,d2)` 的 $F$ 分布测度。 -/
noncomputable def fisherF (d1 d2 : ℕ) : Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (fisherFPDF d1 d2 x))

/-- `q` 是分布 `μ` 的 `p` 分位数，即 $F_\mu(q)=p$。 -/
def IsQuantile (μ : Measure ℝ) (q p : ℝ) : Prop :=
  ProbabilityTheory.cdf μ q = p

/-- 容量为 `n`、来自 $N(\mu,\sigma^2)$ 的独立同分布样本测度。 -/
noncomputable def normalSample (n : ℕ) (μ σ2 : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal μ (Real.toNNReal σ2))

/-- 两组独立正态样本的联合乘积测度：甲组 $N(\mu_1,\sigma_1^2)$ 容量 `n1`，
乙组 $N(\mu_2,\sigma_2^2)$ 容量 `n2`。 -/
noncomputable def twoNormalSample (n1 n2 : ℕ) (μ1 σ1sq μ2 σ2sq : ℝ) :
    Measure ((Fin n1 → ℝ) × (Fin n2 → ℝ)) :=
  (normalSample n1 μ1 σ1sq).prod (normalSample n2 μ2 σ2sq)

/-- 容量为 `n` 的样本均值 $\bar X=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 容量为 `n` 的无偏样本方差 $S^2=\frac{1}{n-1}\sum_{i=1}^n (X_i-\bar X)^2$。 -/
noncomputable def sampleVariance (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, (x i - sampleMean n x) ^ 2

/-- 合并样本方差 $S_p^2=\dfrac{(n_1-1)S_1^2+(n_2-1)S_2^2}{n_1+n_2-2}$。 -/
noncomputable def pooledVariance (n1 n2 : ℕ) (s1sq s2sq : ℝ) : ℝ :=
  (((n1 : ℝ) - 1) * s1sq + ((n2 : ℝ) - 1) * s2sq) / ((n1 : ℝ) + (n2 : ℝ) - 2)

/-- 双样本方差比枢轴量 $F=\dfrac{S_1^2/\sigma_1^2}{S_2^2/\sigma_2^2}$。 -/
noncomputable def varianceRatioPivot (n1 n2 : ℕ) (σ1sq σ2sq : ℝ)
    (xy : (Fin n1 → ℝ) × (Fin n2 → ℝ)) : ℝ :=
  (sampleVariance n1 xy.1 / σ1sq) / (sampleVariance n2 xy.2 / σ2sq)

/-- 等方差双样本均值差枢轴量
$T=\dfrac{(\bar X-\bar Y)-(\mu_1-\mu_2)}{S_p\sqrt{1/n_1+1/n_2}}$。 -/
noncomputable def pooledMeanDiffPivot (n1 n2 : ℕ) (μ1 μ2 : ℝ)
    (xy : (Fin n1 → ℝ) × (Fin n2 → ℝ)) : ℝ :=
  ((sampleMean n1 xy.1 - sampleMean n2 xy.2) - (μ1 - μ2)) /
    Real.sqrt (pooledVariance n1 n2 (sampleVariance n1 xy.1) (sampleVariance n2 xy.2) *
      (1 / (n1 : ℝ) + 1 / (n2 : ℝ)))

/-- 标准抽样分布前提（方差比枢轴量）：在两组独立正态样本下，
$(S_1^2/\sigma_1^2)/(S_2^2/\sigma_2^2)$ 精确服从 $F(n_1-1,n_2-1)$ 分布。 -/
def HasVarianceRatioPivotLaw (n1 n2 : ℕ) (μ1 σ1sq μ2 σ2sq : ℝ) : Prop :=
  (twoNormalSample n1 n2 μ1 σ1sq μ2 σ2sq).map (varianceRatioPivot n1 n2 σ1sq σ2sq) =
    fisherF (n1 - 1) (n2 - 1)

/-- 标准抽样分布前提（等方差均值差枢轴量）：在两组等方差独立正态样本下，
$((\bar X-\bar Y)-(\mu_1-\mu_2))/(S_p\sqrt{1/n_1+1/n_2})$ 精确服从 $t(n_1+n_2-2)$ 分布。 -/
def HasPooledMeanDiffPivotLaw (n1 n2 : ℕ) (μ1 μ2 σsq : ℝ) : Prop :=
  (twoNormalSample n1 n2 μ1 σsq μ2 σsq).map (pooledMeanDiffPivot n1 n2 μ1 μ2) =
    studentT (n1 + n2 - 2)

/-- 方差比的置信区间端点公式（给定下、上分位数 `qlo`,`qhi`）。 -/
noncomputable def varianceRatioCI
    (s1 s2 qlo qhi : ℝ) : ℝ × ℝ :=
  ((s1 ^ 2 / s2 ^ 2) / qhi, (s1 ^ 2 / s2 ^ 2) / qlo)

/-- 两正态总体方差相等未知时均值差的置信区间端点公式
（合并样本方差、自由度 $n_1+n_2-2$，`qt` 为 $t$ 分位数）。 -/
noncomputable def meanDiffCIEqualVar
    (n1 n2 : ℕ) (m1 m2 s1 s2 qt : ℝ) : ℝ × ℝ :=
  let sp2 : ℝ := pooledVariance n1 n2 (s1 ^ 2) (s2 ^ 2)
  let se : ℝ :=
    Real.sqrt (sp2 * (1 / (n1 : ℝ) + 1 / (n2 : ℝ)))
  (m1 - m2 - qt * se, m1 - m2 + qt * se)

end

end awesome_exams.ma212.final.y2022_fall.p3_5
