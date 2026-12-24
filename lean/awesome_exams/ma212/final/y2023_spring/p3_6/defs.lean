module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-6 的给定对象

题面：旧安眠药 A 的平均睡眠时间为 $20.8$ 小时、标准差 $1.6$ 小时。新药 B
据称可比 A 多睡 $3$ 小时以上。收集到 B 的 $4$ 个睡眠时间：$22.7,23.7,24.7,25.7$
（小时）。假定睡眠时间服从正态分布，$\alpha=0.05$，问能否说明 B 达到新疗效。

这里把旧药历史数据给出的标准差 $1.6$ 作为已知总体标准差，对 B 的均值作单侧
$Z$ 检验（若把 B 的方差视为未知而用样本方差做 $t$ 检验，自由度 $3$，
在 $\alpha=0.05$ 下结论同样是“不拒绝”，见注释）。
`data36` 为 B 的 $4$ 个观测；`sampleMean36`、`sampleVar36` 定义样本均值与样本
方差；`zStat36` 为检验统计量
$(\bar x-(20.8+3))/(1.6/\sqrt4)$；`normalQuantile36` 为标准正态 $p$ 分位数；
`RejectClaim36` 为单侧 $5\%$ 拒绝规则。
-/

/-- B 药的四个观测值（小时）。 -/
noncomputable def data36 : Fin 4 → ℝ :=
  ![227 / 10, 237 / 10, 247 / 10, 257 / 10]

/-- 样本均值。 -/
noncomputable def sampleMean36 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- 样本方差 $\frac1{n-1}\sum_i(x_i-\bar x)^2$。 -/
noncomputable def sampleVar36 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - sampleMean36 x) ^ 2

/-- 单侧 $Z$ 检验统计量
$(\bar x-(20.8+3))/(1.6/\sqrt4)$。 -/
noncomputable def zStat36 (x : Fin 4 → ℝ) : ℝ :=
  (sampleMean36 x - (104 / 5 + 3)) / ((8 / 5 : ℝ) / Real.sqrt 4)

/-- 观测数据对应的 $Z$ 统计量。 -/
noncomputable def zObserved36 : ℝ := zStat36 data36

/-- 标准正态分布的 $p$ 分位数。 -/
noncomputable def normalQuantile36 (p : ℝ) : ℝ :=
  sSup {x : ℝ | cdf (gaussianReal 0 1) x ≤ p}

/-- 单侧 $5\%$ 检验的拒绝规则：$Z$ 不小于标准正态 $0.95$ 分位数。 -/
def RejectClaim36 (z : ℝ) : Prop :=
  normalQuantile36 (19 / 20) ≤ z

end

end awesome_exams.ma212.final.y2023_spring.p3_6
