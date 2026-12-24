module

public import awesome_exams.ma212.final.y2021_fall.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-5

原题面：车间生产滚珠的直径服从正态分布。从车间生产的产品中随机取出 9 个，
得样本均值为 $\bar X=15.3$，样本方差为 $S^2=0.36$。
a) 求总体方差 $\sigma^2$ 的 0.95 双侧置信区间。
b) 在显著性水平为 0.05 下判断是否可以认为该车间生产滚珠直径均值 $\mu$ 是 15。
（分位点见试卷最后附表）

独立核算与答案：
a) 记 $q_{\mathrm{low}}$、$q_{\mathrm{high}}$ 为 $\chi^2(8)$ 的精确分位数：
$$\operatorname{cdf}_{\chi^2(8)}(q_{\mathrm{low}})=\frac{1}{40},\qquad
\operatorname{cdf}_{\chi^2(8)}(q_{\mathrm{high}})=\frac{39}{40}.$$
则 $\sigma^2$ 的 0.95 双侧置信区间为
$$\left(\frac{(9-1)S^2}{q_{\mathrm{high}}},
\frac{(9-1)S^2}{q_{\mathrm{low}}}\right).$$
在标准正态抽样模型与枢轴分布前提
$\frac{8S^2}{\sigma^2}\sim\chi^2(8)$ 下，该随机区间覆盖真值 $\sigma^2$ 的
概率为
$$\operatorname{cdf}(q_{\mathrm{high}})-\operatorname{cdf}(q_{\mathrm{low}})
=\frac{39}{40}-\frac{1}{40}=\frac{19}{20}=0.95.$$
代入观测值 $S^2=0.36=\frac{9}{25}$，区间端点为
$\left(\frac{72/25}{q_{\mathrm{high}}},\frac{72/25}{q_{\mathrm{low}}}\right)$；
附表近似值 $q_{\mathrm{low}}\approx2.1797$、$q_{\mathrm{high}}\approx17.5345$
给出近似区间 $(0.1642,1.3213)$。
b) 在 $H_0:\mu=15$（$H_1:\mu\ne15$）、$\alpha=0.05$ 下，
样本 $t$ 统计量
$$t=\frac{\bar X-15}{\sqrt{S^2/9}}
=\frac{15.3-15}{\sqrt{0.36/9}}
=\frac{0.3}{0.2}=\frac32.$$
精确双侧临界值 $q$ 满足
$\operatorname{cdf}_{t(8)}(q)=1-\alpha/2=\frac{39}{40}$
（附表近似 $q\approx2.3060$）。因 $|t|=\frac32<q$，不拒绝 $H_0$，
可以认为 $\mu=15$。
-/

/-- 3-5(a) 题：在正态样本与 $\chi^2(8)$ 枢轴分布模型下，
由精确 $\chi^2(8)$ 分位数构造的 $\sigma^2$ 双侧置信区间覆盖概率为
$0.95=19/20$；对观测样本 $S^2=9/25$ 给出相应端点公式，
且精确分位数与置信区间端点满足无条件数值包络
$q_{\mathrm{low}}\in(2.179,2.180)$、$q_{\mathrm{high}}\in(17.534,17.535)$、
下端点 $\in(0.1642,0.1643)$、上端点 $\in(1.321,1.322)$。 -/
abbrev p3_5_1_stmt.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 9 → Ω → ℝ) (μ σ : ℝ) (ω0 : Ω),
    0 < σ →
    IsNormalSample 9 μ σ P X →
    HasChiSquarePivot 9 σ P X →
    sampleMean X ω0 = (153 : ℝ) / 10 →
    sampleVariance X ω0 = (9 : ℝ) / 25 →
    let qLow := cdfQuantile (chiSquareMeasure 8) (1 / 40)
    let qHigh := cdfQuantile (chiSquareMeasure 8) (39 / 40)
    let ci := varianceConfidenceInterval 9 (sampleVariance X ω0) qLow qHigh
    IsQuantile (chiSquareMeasure 8) (1 / 40) qLow ∧
    IsQuantile (chiSquareMeasure 8) (39 / 40) qHigh ∧
    ((2179 : ℝ) / 1000 < qLow ∧ qLow < (2180 : ℝ) / 1000) ∧
    ((17534 : ℝ) / 1000 < qHigh ∧ qHigh < (17535 : ℝ) / 1000) ∧
    P.real {ω : Ω | VarianceCovered 9 σ X ω qLow qHigh} = (19 : ℝ) / 20 ∧
    ci = (((72 : ℝ) / 25) / qHigh, ((72 : ℝ) / 25) / qLow) ∧
    ((1642 : ℝ) / 10000 < ci.1 ∧ ci.1 < (1643 : ℝ) / 10000) ∧
    ((1321 : ℝ) / 1000 < ci.2 ∧ ci.2 < (1322 : ℝ) / 1000)

/-- 3-5(b) 题：在 $H_0:\mu=15$、$H_1:\mu\ne15$、$\alpha=0.05$、
正态样本与 $t(8)$ 抽样分布模型下，双侧拒绝域 $\{|t|>q\}$ 的概率精确等于
显著性水平 $1/20$；观测样本 $t$ 统计量为 $3/2$，
且按精确 $t(8)$ 的 $0.975$ 分位数检验不拒绝 $H_0$（认为 $\mu=15$）。 -/
abbrev p3_5_2_stmt.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 9 → Ω → ℝ) (μ σ : ℝ) (ω0 : Ω),
    0 < σ →
    IsNormalSample 9 μ σ P X →
    HasStudentTPivot 9 μ P X →
    H0Mean35 μ →
    sampleMean X ω0 = (153 : ℝ) / 10 →
    sampleVariance X ω0 = (9 : ℝ) / 25 →
    let tStat : Ω → ℝ := sampleTStatistic 9 15 X
    let q := cdfQuantile (studentTMeasure 8) (1 - alpha35 / 2)
    IsQuantile (studentTMeasure 8) (1 - alpha35 / 2) q ∧
    P.real {ω : Ω | q < |tStat ω|} = (1 : ℝ) / 20 ∧
    tStat ω0 = (3 : ℝ) / 2 ∧
    tTestNotRejectTwoSided (tStat ω0) q

/-- 第 3-5 题：(a)、(b) 两问的合取。 -/
abbrev p3_5_stmt.{u} : Prop :=
  p3_5_1_stmt.{u} ∧ p3_5_2_stmt.{u}

end

end awesome_exams.ma212.final.y2021_fall.p3_5
