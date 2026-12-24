module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_6

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-6 的给定概念

原题面：设某次考试的考生成绩服从正态分布，从中随机的抽取 $36$ 位考生的
成绩，算得平均成绩 $66.5$ 分，标准差为 $15$ 分，问在显著性水平 $0.05$ 下，
是否可以认为这次考试全体考生的平均成绩为 $70$ 分？给出检验过程。

独立计算：设总体 $X\sim N(\mu,\sigma^2)$，$\sigma$ 未知，检验
$H_0:\mu=70$ 对 $H_1:\mu\ne70$，显著性水平 $\alpha=0.05$。取 $t$ 统计量
$$t=\frac{\bar x-\mu_0}{s/\sqrt n}
=\frac{66.5-70}{15/\sqrt{36}}
=\frac{-3.5}{2.5}=-\frac75=-1.4.$$
在 $H_0:\mu=70$ 下，枢轴量 $T=(\bar X-70)/(S/\sqrt{36})\sim t(35)$。
设 $q$ 为 $t(35)$ 的精确 $0.975$ 下分位数（附表值 $t_{0.975}(35)\approx2.03$），
则双侧拒绝域 $\{|T|>q\}$ 在 $H_0$ 下的犯第一类错误概率恰好等于 $\alpha=0.05$；
而由密度下界可直接无条件证得 $F_{t(35)}(7/5)<39/40$，故 $|t|=7/5<q$，
在显著性水平 $0.05$ 下不拒绝 $H_0$，即可以认为全体考生平均成绩为 $70$ 分。

形式化约定：$t$ 分布由显式密度 `studentTPDF`、`studentT` 严格定义；
`IsQuantile μ q p` 表示 `cdf μ q = p`；
以 `normalSample36 μ σ2` 表示来自 $N(\mu,\sigma^2)$ 的 $36$ 个独立同分布样本，
`HasStudentTPivotLaw36 μ σ2` 表示标准 $t(35)$ 枢轴分布前提。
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

/-- `q` 是分布 `μ` 的 `p` 分位数，即 $F_\mu(q)=p$。 -/
def IsQuantile (μ : Measure ℝ) (q p : ℝ) : Prop :=
  ProbabilityTheory.cdf μ q = p

/-- 本题样本容量 $n=36$。 -/
abbrev sampleSize36 : ℕ := 36

/-- 原假设待检验均值 $\mu_0=70$。 -/
def nullMean36 : ℝ := 70

/-- 显著性水平 $\alpha=0.05=1/20$。 -/
noncomputable def alpha36 : ℝ := 1 / 20

/-- 原假设 $H_0:\mu=70$。 -/
def H0_36 (μ : ℝ) : Prop :=
  μ = nullMean36

/-- 备择假设 $H_1:\mu\ne 70$。 -/
def H1_36 (μ : ℝ) : Prop :=
  μ ≠ nullMean36

/-- 来自正态总体 $N(\mu,\sigma^2)$ 的容量 $36$ 独立同分布样本测度。 -/
noncomputable def normalSample36 (μ σ2 : ℝ) : Measure (Fin sampleSize36 → ℝ) :=
  Measure.pi (fun _ : Fin sampleSize36 => gaussianReal μ (Real.toNNReal σ2))

/-- 容量 $36$ 的样本均值 $\bar X=\frac{1}{36}\sum_{i=1}^{36} X_i$。 -/
noncomputable def sampleMean36 (x : Fin sampleSize36 → ℝ) : ℝ :=
  (1 / (sampleSize36 : ℝ)) * ∑ i : Fin sampleSize36, x i

/-- 容量 $36$ 的无偏样本方差 $S^2=\frac{1}{35}\sum_{i=1}^{36}(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance36 (x : Fin sampleSize36 → ℝ) : ℝ :=
  (1 / ((sampleSize36 : ℝ) - 1)) * ∑ i : Fin sampleSize36, (x i - sampleMean36 x) ^ 2

/-- 单样本 $t$ 枢轴量 $T(\mu_0)=\dfrac{\bar X-\mu_0}{S/\sqrt{36}}$。 -/
noncomputable def studentPivot36 (μ0 : ℝ) (x : Fin sampleSize36 → ℝ) : ℝ :=
  (sampleMean36 x - μ0) / (Real.sqrt (sampleVariance36 x) / Real.sqrt (sampleSize36 : ℝ))

/-- 标准抽样分布前提：在 $N(\mu,\sigma^2)$（$\sigma^2>0$）独立同分布样本下，
枢轴量 $(\bar X-\mu)/(S/\sqrt{36})$ 精确服从 $t(35)$ 分布。 -/
def HasStudentTPivotLaw36 (μ σ2 : ℝ) : Prop :=
  (normalSample36 μ σ2).map (studentPivot36 μ) = studentT 35

/-- 临界值为 `q` 的双侧 $t$ 检验拒绝域 $\{x : |T(70)(x)| > q\}$。 -/
def rejectRegion36 (q : ℝ) : Set (Fin sampleSize36 → ℝ) :=
  {x : Fin sampleSize36 → ℝ | q < |studentPivot36 nullMean36 x|}

/-- 单样本均值双侧 $t$ 检验统计量
$t=\dfrac{\bar x-\mu_0}{s/\sqrt n}$。 -/
noncomputable def testStatistic36
    (n : ℕ) (μ0 xbar s : ℝ) : ℝ :=
  (xbar - μ0) / (s / Real.sqrt (n : ℝ))

/-- 观测样本在临界值 `q` 下的双侧拒绝判定：$|t_{\mathrm{obs}}| > q$。 -/
def rejectObserved36 (q : ℝ) : Prop :=
  q < |testStatistic36 sampleSize36 nullMean36 66.5 15|

end

end awesome_exams.ma212.final.y2022_fall.p3_6
