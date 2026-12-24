module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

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

建模约定：
- 自由度 `ν` 的 $t$ 分布用显式密度测度 `tMeasure36 ν` 定义：
  $$f_\nu(t)=\frac{\Gamma((\nu+1)/2)}
    {\sqrt{\nu\pi}\,\Gamma(\nu/2)}
    \left(1+\frac{t^2}{\nu}\right)^{-(\nu+1)/2};$$
- `tStat36 xbar s n μ0 = (bar x-μ0)/(s/√n)` 是检验统计量；
- `IsTwoSidedCriticalT ν α c` 是自由度 `ν` 的 $t$ 分布在显著性水平
  `α` 下的精确双侧临界值定义：`c>0` 且
  $$P\{|t(\nu)|\le c\}=1-\alpha;$$
  它不使用近似表值；
- 考虑原假设 $H_0:\mu=\mu_0$ 对双侧备择 $H_1:\mu\ne\mu_0$，
  检验统计量 $t=(\bar x-\mu_0)/(s/\sqrt n)\sim t(n-1)$（H0 下）：
  - `TwoSidedMeanTestRejects n μ0 xbar s α` 表示存在精确双侧临界值
    `c` 使 `P(|t(n-1)|≤c)=1-α` 且观测值落入拒绝域 `|t|≥c`；
  - `TwoSidedMeanTestAccepts n μ0 xbar s α` 表示存在精确双侧临界值
    `c` 使 `P(|t(n-1)|≤c)=1-α` 且观测值不在拒绝域 `|t|<c`
    （即不拒绝 $H_0$）。
- 附表 $t_{0.975}(35)=2.0301$ 只是近似值（实际精确双侧临界值
  $c\approx2.030108$），在命题中作为显式近似条件
  `|c - 20301/10000| < 1/100` 使用，不写严格等式。
-/

/-- 自由度 `ν` 的 $t$ 分布密度函数。 -/
noncomputable def tPDF36 (ν x : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) /
      (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
    Real.rpow (1 + x ^ 2 / ν) (-(ν + 1) / 2)

/-- 自由度 `ν` 的 $t$ 分布测度（由显式密度定义）。 -/
noncomputable def tMeasure36 (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tPDF36 ν x))

/-- 总体均值检验统计量 $t=(\bar x-\mu_0)/(s/\sqrt n)$。 -/
noncomputable def tStat36 (xbar s : ℝ) (n : ℕ) (μ0 : ℝ) : ℝ :=
  (xbar - μ0) / (s / Real.sqrt (n : ℝ))

/-- 自由度 `ν` 的 $t$ 分布在显著性水平 `α` 下的精确双侧临界值：
`c>0` 且 `P(|t(ν)|≤c)=1-α`。 -/
def IsTwoSidedCriticalT (ν α c : ℝ) : Prop :=
  0 < c ∧ (tMeasure36 ν).real {u : ℝ | |u| ≤ c} = 1 - α

/-- 双侧 $t$ 检验（$H_0:\mu=\mu_0$，$H_1:\mu\ne\mu_0$）在水平 `α`
下拒绝 $H_0$：存在精确双侧临界值 `c` 使 `|t|≥c`。 -/
def TwoSidedMeanTestRejects
    (n : ℕ) (μ0 xbar s α : ℝ) : Prop :=
  ∃ c : ℝ,
    IsTwoSidedCriticalT ((n : ℝ) - 1) α c ∧
    c ≤ |tStat36 xbar s n μ0|

/-- 双侧 $t$ 检验（$H_0:\mu=\mu_0$，$H_1:\mu\ne\mu_0$）在水平 `α`
下不拒绝 $H_0$：存在精确双侧临界值 `c` 使 `|t|<c`。 -/
def TwoSidedMeanTestAccepts
    (n : ℕ) (μ0 xbar s α : ℝ) : Prop :=
  ∃ c : ℝ,
    IsTwoSidedCriticalT ((n : ℝ) - 1) α c ∧
    |tStat36 xbar s n μ0| < c

end

end awesome_exams.ma212.final.y2019_spring.p3_6
