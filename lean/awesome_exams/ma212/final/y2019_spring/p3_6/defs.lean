module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-6 的给定对象

原题面：设某次考试的考生成绩服从正态分布 $X\sim N(\mu,\sigma^2)$，
从中随机地抽取 $36$ 位考生的成绩，算得他们的平均成绩为 $66.5$，
标准差为 $15$ 分。问在显著性水平 $0.05$ 下，是否可以认为这次考试
全体考生的平均成绩为 $70$ 分？并给出具体检验过程。
（注：$\Phi(1.96)=0.975$，$\Phi(1.645)=0.95$，t 分布表
$P\{t(n)\le t_\alpha(n)\}=\alpha$，
$t_{0.95}(35)=1.6896$，$t_{0.975}(35)=2.0301$，
$t_{0.95}(36)=1.6883$，$t_{0.975}(36)=2.0281$。）

建模约定（参考同卷 3-4，建立完整正态样本抽样模型与 $t$ 分布测度）：
- `normalSampleLaw36 n μ v` 是独立同分布正态样本
  $X_1,\dots,X_n\stackrel{\mathrm{iid}}{\sim}N(\mu,v)$（`v : ℝ≥0` 为方差
  $\sigma^2$）的联合分布（乘积测度 `Measure.pi`）；
- `sampleMean36`、`sampleVar36`、`sampleSd36` 分别为样本均值 $\bar X$、
  无偏样本方差 $S^2$ 和样本标准差 $S=\sqrt{S^2}$；
- `tStat36 xbar s n μ0 = (xbar - μ0) / (s / √n)` 是单样本 $t$ 检验统计量；
- `meanPivot36 n μ0 x = tStat36 (sampleMean36 n x) (sampleSd36 n x) n μ0`
  是样本上的 $t$ 枢轴量；
- 自由度 `ν` 的 $t$ 分布用显式密度测度 `tMeasure36 ν` 定义：
  $$f_\nu(t)=\frac{\Gamma((\nu+1)/2)}
    {\sqrt{\nu\pi}\,\Gamma(\nu/2)}
    \left(1+\frac{t^2}{\nu}\right)^{-(\nu+1)/2};$$
- `HasMeanPivotLaw36 n μ v` 是正态抽样分布模型谓词：在 $H_0:\mu=\mu_0$
  下，枢轴量 `meanPivot36 n μ` 在 `normalSampleLaw36 n μ v` 下的像测度
  恰为 `tMeasure36 (n - 1)`；
- `IsLowerQuantileT ν p c` 严格对应题面附表定义：
  $$P\{t(\nu)\le c\}=p,$$
  即 `tMeasure36 ν (Set.Iic c) = ENNReal.ofReal p`；
- `IsTwoSidedCriticalT ν α c` 是自由度 `ν` 的 $t$ 分布在显著性水平 `α`
  下的双侧临界值：`c > 0` 且 `P(|t(ν)| ≤ c) = 1 - α`（即双侧尾概率
  `P(|t(ν)| > c) = α`）；
- `TwoSidedMeanTestRejects` 与 `TwoSidedMeanTestAccepts` 分别表示双侧
  $t$ 检验在水平 `α` 下拒绝/不拒绝原假设 $H_0:\mu=\mu_0$。
-/

/-- 来自 $N(\mu,v)$（`v` 为方差 $\sigma^2$）的容量 `n` 独立样本
$X_1,\dots,X_n$ 的联合分布（乘积测度）。 -/
noncomputable def normalSampleLaw36
    (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal μ v)

/-- 样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean36 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 无偏样本方差 $S^2=\frac1{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVar36 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) *
    ∑ i : Fin n, (x i - sampleMean36 n x) ^ 2

/-- 样本标准差 $S=\sqrt{S^2}$。 -/
noncomputable def sampleSd36 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (sampleVar36 n x)

/-- 总体均值检验统计量 $t=(\bar x-\mu_0)/(s/\sqrt n)$。 -/
noncomputable def tStat36 (xbar s : ℝ) (n : ℕ) (μ0 : ℝ) : ℝ :=
  (xbar - μ0) / (s / Real.sqrt (n : ℝ))

/-- 样本均值 $t$ 枢轴量 $T=(\bar X-\mu_0)/(S/\sqrt n)$。 -/
noncomputable def meanPivot36
    (n : ℕ) (μ0 : ℝ) (x : Fin n → ℝ) : ℝ :=
  tStat36 (sampleMean36 n x) (sampleSd36 n x) n μ0

/-- 自由度 `ν` 的 $t$ 分布密度函数。 -/
noncomputable def tPDF36 (ν x : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) /
      (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
    Real.rpow (1 + x ^ 2 / ν) (-(ν + 1) / 2)

/-- 自由度 `ν` 的 $t$ 分布测度（由显式密度定义）。 -/
noncomputable def tMeasure36 (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tPDF36 ν x))

/-- 正态抽样分布前提：在 `normalSampleLaw36 n μ v` 下，
均值 $t$ 枢轴量的分布为 `tMeasure36 (n - 1)`。 -/
def HasMeanPivotLaw36 (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Prop :=
  Measure.map (meanPivot36 n μ) (normalSampleLaw36 n μ v) =
    tMeasure36 ((n : ℝ) - 1)

/-- 自由度 `ν` 的 $t$ 分布下尾分位数定义（与题面附表一致）：
$P\{t(\nu)\le c\}=p$，即 `tMeasure36 ν (Set.Iic c) = ENNReal.ofReal p`。 -/
def IsLowerQuantileT (ν p c : ℝ) : Prop :=
  tMeasure36 ν (Set.Iic c) = ENNReal.ofReal p

/-- 自由度 `ν` 的 $t$ 分布在显著性水平 `α` 下的精确双侧临界值：
`c > 0` 且 `P(|t(ν)| ≤ c) = 1 - α`。 -/
def IsTwoSidedCriticalT (ν α c : ℝ) : Prop :=
  0 < c ∧ (tMeasure36 ν).real {u : ℝ | |u| ≤ c} = 1 - α

/-- 双侧 $t$ 检验（$H_0:\mu=\mu_0$，$H_1:\mu\ne\mu_0$）在水平 `α`
下拒绝 $H_0$：存在精确双侧临界值 `c` 使 `|t| ≥ c`。 -/
def TwoSidedMeanTestRejects
    (n : ℕ) (μ0 xbar s α : ℝ) : Prop :=
  ∃ c : ℝ,
    IsTwoSidedCriticalT ((n : ℝ) - 1) α c ∧
    c ≤ |tStat36 xbar s n μ0|

/-- 双侧 $t$ 检验（$H_0:\mu=\mu_0$，$H_1:\mu\ne\mu_0$）在水平 `α`
下不拒绝 $H_0$：存在精确双侧临界值 `c` 使 `|t| < c`。 -/
def TwoSidedMeanTestAccepts
    (n : ℕ) (μ0 xbar s α : ℝ) : Prop :=
  ∃ c : ℝ,
    IsTwoSidedCriticalT ((n : ℝ) - 1) α c ∧
    |tStat36 xbar s n μ0| < c

end

end awesome_exams.ma212.final.y2019_spring.p3_6
