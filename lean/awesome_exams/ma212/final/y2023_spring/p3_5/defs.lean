module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-5 的给定对象

题面：设零件长度 $X\sim N(\mu,\sigma^2)$，抽查 $16$ 个零件，测得
$\bar x=12$、$s^2=4$。
(1) 求 $\sigma^2$ 的置信度 $95\%$ 的置信区间（精确到小数点后两位）；
(2) 在 $5\%$ 显著性水平下，能否认为零件长度为 $13$ mm。

Mathlib 没有现成的 $\chi^2$ 与 $t$ 分布，这里严格定义：
`chiSquareMeasure35 ν` 为自由度 $\nu$ 的 $\chi^2$ 分布（形状 $\nu/2$、速率
$1/2$ 的 Gamma 测度）；`studentTMeasure35 ν` 为独立 $Z\sim N(0,1)$ 与
$V\sim\chi^2(\nu)$ 的比值 $Z/\sqrt{V/\nu}$ 的分布。
`chiSquareQuantile35 ν p`、`studentTQuantile35 ν p` 通过分布函数定义分位数
$\inf\{x:F(x)\ge p\}$ 的等价上确界形式。
`sampleMean35`、`sampleVar35` 为样本均值、样本方差；`ciLowerStat35`、
`ciUpperStat35` 为基于枢轴量的随机置信区间端点。
-/

/-- 自由度 $\nu$ 的 $\chi^2$ 分布（Gamma 形状 $\nu/2$、速率 $1/2$）。 -/
noncomputable def chiSquareMeasure35 (ν : ℝ) : Measure ℝ :=
  gammaMeasure (ν / 2) (1 / 2 : ℝ)

/-- 自由度 $\nu$ 的 $t$ 分布：$Z/\sqrt{V/\nu}$ 的分布。 -/
noncomputable def studentTMeasure35 (ν : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSquareMeasure35 ν)).map
    (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν))

/-- 自由度 $\nu$ 的 $\chi^2$ 分布的 $p$ 分位数。 -/
noncomputable def chiSquareQuantile35 (ν p : ℝ) : ℝ :=
  sSup {x : ℝ | cdf (chiSquareMeasure35 ν) x ≤ p}

/-- 自由度 $\nu$ 的 $t$ 分布的 $p$ 分位数。 -/
noncomputable def studentTQuantile35 (ν p : ℝ) : ℝ :=
  sSup {x : ℝ | cdf (studentTMeasure35 ν) x ≤ p}

/-- 样本均值。 -/
noncomputable def sampleMean35 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- 样本方差 $\frac1{n-1}\sum_i(x_i-\bar x)^2$。 -/
noncomputable def sampleVar35 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - sampleMean35 x) ^ 2

/-- 随机样本下 $\sigma^2$ 的置信区间下端
$\frac{(n-1)S^2}{\chi^2_{0.975}(n-1)}$。 -/
noncomputable def ciLowerStat35 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1) * sampleVar35 x /
    chiSquareQuantile35 ((n : ℝ) - 1) (39 / 40)

/-- 随机样本下 $\sigma^2$ 的置信区间上端
$\frac{(n-1)S^2}{\chi^2_{0.025}(n-1)}$。 -/
noncomputable def ciUpperStat35 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1) * sampleVar35 x /
    chiSquareQuantile35 ((n : ℝ) - 1) (1 / 40)

/-- 由 $\bar x=12$、$s^2=4$、$n=16$ 得到的 $\sigma^2$ 置信区间下端。 -/
noncomputable def ciObservedLower35 : ℝ :=
  (15 : ℝ) * 4 / chiSquareQuantile35 15 (39 / 40)

/-- 由 $\bar x=12$、$s^2=4$、$n=16$ 得到的 $\sigma^2$ 置信区间上端。 -/
noncomputable def ciObservedUpper35 : ℝ :=
  (15 : ℝ) * 4 / chiSquareQuantile35 15 (1 / 40)

/-- 检验 $H_0:\mu=13$ 的 $t$ 统计量
$(\bar x-13)/(s/\sqrt n)$，其中 $n=16$。 -/
noncomputable def tStat35 (xbar s2 : ℝ) : ℝ :=
  (xbar - 13) / (Real.sqrt s2 / Real.sqrt 16)

/-- 观测值 $\bar x=12$、$s^2=4$ 对应的 $t$ 统计量。 -/
noncomputable def tObserved35 : ℝ := tStat35 12 4

/-- $5\%$ 双侧 $t$ 检验的拒绝规则：$|t|$ 大于自由度 $15$ 的 $0.975$ 分位数。 -/
def RejectMean13_35 (t : ℝ) : Prop :=
  studentTQuantile35 15 (39 / 40) < |t|

end

end awesome_exams.ma212.final.y2023_spring.p3_5
