module

public import awesome_exams.ma212.final.y2021_fall.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-6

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

独立核算与答案：
检验 $H_0:\sigma_1^2=\sigma_2^2$ vs $H_1:\sigma_1^2\ne\sigma_2^2$，
双侧检验统计量
$$F=\frac{S_1^2}{S_2^2}=\frac{3}{2}.$$
自由度 $(n_1-1,n_2-1)=(9,14)$。精确临界值
$q_{\mathrm{low}},q_{\mathrm{high}}$ 满足
$$\operatorname{cdf}_{F(9,14)}(q_{\mathrm{low}})=\frac{1}{40},\qquad
\operatorname{cdf}_{F(9,14)}(q_{\mathrm{high}})=\frac{39}{40}.$$
附表近似 $q_{\mathrm{low}}\approx0.2633$、$q_{\mathrm{high}}\approx3.2093$，
而 $0.2633<1.5<3.2093$（按精确分位数为
$q_{\mathrm{low}}<3/2<q_{\mathrm{high}}$），故不拒绝 $H_0$，
不能认为两种方法的总体方差有显著差异。
-/

/-- 3-6 题：在独立正态样本模型与 $H_0:\sigma_1^2=\sigma_2^2$、
$F(9,14)$ 抽样分布前提、$\alpha=0.05$ 下，
双侧拒绝域 $\{F<q_{\mathrm{low}}\lor q_{\mathrm{high}}<F\}$ 的概率精确等于显著性水平
$1/20$；观测方差比 $F=3/2$ 严格位于精确 $F(9,14)$ 分位数
$q_{\mathrm{low}}$ 与 $q_{\mathrm{high}}$ 之间，故不拒绝 $H_0$，
不能认为两总体方差有显著差异。 -/
abbrev p3_6_stmt.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 10 → Ω → ℝ) (Y : Fin 15 → Ω → ℝ)
    (μ1 μ2 σ1 σ2 : ℝ) (ω0 : Ω),
    0 < σ1 → 0 < σ2 →
    IsTwoNormalSamples 10 15 μ1 μ2 σ1 σ2 P X Y →
    HasFStatisticLaw 10 15 σ1 σ2 P X Y →
    H0VarianceEquality36 σ1 σ2 →
    sampleMean X ω0 = (60 : ℝ) →
    sampleVariance X ω0 = (3 : ℝ) →
    sampleMean Y ω0 = (70 : ℝ) →
    sampleVariance Y ω0 = (2 : ℝ) →
    let fStat : Ω → ℝ := fun ω => fStatistic36 (sampleVariance X ω) (sampleVariance Y ω)
    let qLow := cdfQuantile (fMeasure 9 14) (alpha36 / 2)
    let qHigh := cdfQuantile (fMeasure 9 14) (1 - alpha36 / 2)
    IsQuantile (fMeasure 9 14) (alpha36 / 2) qLow ∧
    IsQuantile (fMeasure 9 14) (1 - alpha36 / 2) qHigh ∧
    P.real {ω : Ω | fStat ω < qLow ∨ qHigh < fStat ω} = (1 : ℝ) / 20 ∧
    fStat ω0 = (3 : ℝ) / 2 ∧
    fTestNotRejectTwoSided (fStat ω0) qLow qHigh

end

end awesome_exams.ma212.final.y2021_fall.p3_6
