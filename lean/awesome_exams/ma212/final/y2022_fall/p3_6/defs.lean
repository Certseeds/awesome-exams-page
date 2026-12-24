module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_6

open MeasureTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-6 的给定概念

原题面：设某次考试的考生成绩服从正态分布，从中随机的抽取 $36$ 位考生的
成绩，算得平均成绩 $66.5$ 分，标准差为 $15$ 分，问在显著性水平 $0.05$ 下，
是否可以认为这次考试全体考生的平均成绩为 $70$ 分？给出检验过程。

独立计算：设总体 $X\sim N(\mu,\sigma^2)$，$\sigma$ 未知，检验
$H_0:\mu=70$ 对 $H_1:\mu\ne70$。取 $t$ 统计量
$$t=\frac{\bar x-\mu_0}{s/\sqrt n}
=\frac{66.5-70}{15/\sqrt{36}}
=\frac{-3.5}{2.5}=-\frac75=-1.4.$$
自由度 $n-1=35$，附表临界值 $t_{0.975}(35)=2.03$，而
$|t|=1.4<2.03$，故在显著性水平 $0.05$ 下不拒绝 $H_0$，
即不能拒绝“全体考生平均成绩为 $70$ 分”的假定（可以认为平均成绩为 $70$ 分）。

形式化约定：$t$ 分布由显式密度 `studentTPDF`、`studentT` 严格定义；
`IsQuantile μ q p` 表示 `cdf μ q = p`。命题断言检验统计量等于 $-7/5$，
存在 $t(35)$ 的 $0.975$ 分位数大于 $|t|=7/5$（故不拒绝 $H_0$），
且 $|t|<2.03$（与附表临界值比较的结果一致）。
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

/-- 单样本均值双侧 $t$ 检验统计量
$t=\dfrac{\bar x-\mu_0}{s/\sqrt n}$。 -/
noncomputable def testStatistic36
    (n : ℕ) (μ0 xbar s : ℝ) : ℝ :=
  (xbar - μ0) / (s / Real.sqrt (n : ℝ))

end

end awesome_exams.ma212.final.y2022_fall.p3_6
