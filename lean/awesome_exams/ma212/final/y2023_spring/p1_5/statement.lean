module

public import awesome_exams.ma212.final.y2023_spring.p1_5.defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-5

原题面：已知正态分布总体的标准差是 $5$，但均值未知。原假设 $H_0:\mu\le 80$，
备择假设 $H_1:\mu>80$。随机抽取 $4$ 个数据检验，若样本均值不小于 $84.9$ 则拒绝
零假设，求显著性水平 $\alpha$。

选项：A. $0.01$；B. $0.025$；C. $0.05$；D. $0.1$。

独立计算：已知方差 $\sigma^2=25$、样本量 $n=4$，故
$\bar X\sim N(\mu,25/4)$，标准差为 $5/2=2.5$。在边界 $\mu=80$ 处，
$$P_{80}(\bar X\ge84.9)
=P\!\left(\frac{\bar X-80}{2.5}\ge\frac{84.9-80}{2.5}\right)
=P(Z\ge1.96),$$
其中 $Z\sim N(0,1)$。由题给分位数 $U_{0.975}=1.96$（即
$\Phi(1.96)\approx0.975$）得该尾部概率约为 $0.025$；且对 $\mu\le80$ 该拒绝概率
不超过边界处取值，故显著性水平为 $0.025$，选 B。形式化中用精确正态尾概率
$1-\Phi(1.96)$ 表示该值（表格 $1.96$ 为四舍五入值，故不写成严格等于 $0.025$）。
-/

/-- 1-5 题：临界标准化阈值 `(84.9 - 80) / (5 / √4)` 化简为 `49 / 25`（即 `1.96`）；
在 $H_0$ 边界 $\mu=80$ 时拒绝概率等于 `α = 1 - Φ(49/25)`，对所有 $\mu\le80$ 该概率不超过 `α`；
无条件有 `0.024 < α < 0.026`，且 `α` 严格最接近选项 B（`0.025`）而非 A（`0.01`）、C（`0.05`）、D（`0.1`）。 -/
abbrev p1_5_stmt : Prop :=
  let α : ℝ := 1 - cdf (gaussianReal 0 1) (49 / 25)
  (849 / 10 - 80) / (5 / Real.sqrt 4) = 49 / 25 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin 4 → Ω → ℝ),
      (∀ i : Fin 4, HasLaw (X i) (gaussianReal 80 25) P) →
      iIndepFun X P →
      rejectProb15 P X = α) ∧
    (∀ (μ : ℝ), μ ≤ 80 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin 4 → Ω → ℝ),
        (∀ i : Fin 4, HasLaw (X i) (gaussianReal μ 25) P) →
        iIndepFun X P →
        rejectProb15 P X ≤ α) ∧
    (24 / 1000 < α ∧ α < 26 / 1000) ∧
    (|α - 25 / 1000| < |α - 1 / 100| ∧
      |α - 25 / 1000| < |α - 5 / 100| ∧
      |α - 25 / 1000| < |α - 1 / 10|)

end

end awesome_exams.ma212.final.y2023_spring.p1_5
