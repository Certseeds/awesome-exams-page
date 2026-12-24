module

public import awesome_exams.ma212.final.y2022_fall.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-5

原题面：假设人体身高服从正态分布，今抽测甲、乙两地区 18 岁~25 岁女青年
身高的数据如下：甲地区抽取 $10$ 名，样本均值 $1.64$ m，样本标准差 $0.2$ m；
乙地区抽取 $10$ 名，样本均值 $1.62$ m，样本标准差 $0.4$ m。
(1) 求两正态总体方差比的置信水平为 $95\%$ 的置信区间；
(2) 假设甲地区和乙地区女青年身高的方差相等且未知，求两正态总体均值差的
置信水平为 $95\%$ 的置信区间。

独立计算与答案：
- (1) $s_1^2/s_2^2=(0.2/0.4)^2=1/4$。设 $q_{0.025},q_{0.975}$ 为 $F(9,9)$
  的精确下、上分位数，则 $q_{0.025}q_{0.975}=1$，方差比的 95% 置信区间为
  $$\left(\frac{1}{4q_{0.975}},\ \frac{q_{0.975}}4\right).$$
  在双样本正态模型及 $F(9,9)$ 枢轴分布前提下，该随机置信区间覆盖真值
  $\sigma_1^2/\sigma_2^2$ 的概率精确等于 $19/20$。
  结合附表 $F_{0.975}(9,9)=4.03$ 对应的真实非空误差界 $|q_{0.975}-4.03|\le 0.01$
  （真值约 $4.026$），观测区间端点落在 $[0.0618,0.0622]$ 与 $[1.005,1.010]$ 内
  （表值近似为 $(0.0620,\ 1.0075)$）。
- (2) 合并样本方差 $s_p^2=0.1$，标准误
  $\sqrt{0.1(1/10+1/10)}=\sqrt{1/50}$，均值差为 $1.64-1.62=1/50$。
  设 $q_{0.975}(18)$ 为 $t(18)$ 的精确 $0.975$ 分位数，则 95% 置信区间为
  $$\left(\frac{1}{50}-q_{0.975}(18)\sqrt{1/50},\
         \frac{1}{50}+q_{0.975}(18)\sqrt{1/50}\right).$$
  在等方差双样本正态模型及 $t(18)$ 枢轴分布前提下，该随机置信区间覆盖真值
  $\mu_1-\mu_2$ 的概率精确等于 $19/20$。
  结合附表 $t_{0.975}(18)=2.10$ 对应的真实非空误差界 $|q_{0.975}(18)-2.10|\le 0.01$
  （真值约 $2.1009$），观测区间端点落在 $[-0.279,-0.275]$ 与 $[0.315,0.319]$ 内
  （表值近似为 $(-0.277,\ 0.317)$）。

形式化约定：命题同时断言精确分位数的存在性、精确端点公式、在真实非空表值误差界
下的数值包络，以及在标准双样本正态枢轴模型下的精确 $95\%$ 覆盖概率，
不把附表近似值当作精确分位数。
-/

/-- 3-5(1)：两正态总体方差比的 95% 置信区间，包含分位数存在性、倒数关系
`qlo * qhi = 1`、精确观测端点 `(1 / (4 * qhi), qhi / 4)`、表值误差界下的数值包络，
以及双样本正态模型下的精确 95% 覆盖概率。 -/
abbrev p3_5_1_stmt : Prop :=
  (∃ qlo qhi : ℝ,
    IsQuantile (fisherF 9 9) qlo (1 / 40) ∧
      IsQuantile (fisherF 9 9) qhi (39 / 40)) ∧
    (∀ qlo qhi : ℝ,
      IsQuantile (fisherF 9 9) qlo (1 / 40) →
        IsQuantile (fisherF 9 9) qhi (39 / 40) →
          qlo * qhi = 1 ∧
            varianceRatioCI 0.2 0.4 qlo qhi =
              (1 / (4 * qhi), qhi / 4) ∧
            (|qhi - 403 / 100| ≤ 1 / 100 →
              (varianceRatioCI 0.2 0.4 qlo qhi).1 ∈
                  Set.Icc (618 / 10000 : ℝ) (622 / 10000) ∧
                (varianceRatioCI 0.2 0.4 qlo qhi).2 ∈
                  Set.Icc (1005 / 1000 : ℝ) (1010 / 1000)) ∧
            (∀ (μ1 σ1sq μ2 σ2sq : ℝ), 0 < σ1sq → 0 < σ2sq →
              HasVarianceRatioPivotLaw 10 10 μ1 σ1sq μ2 σ2sq →
                (twoNormalSample 10 10 μ1 σ1sq μ2 σ2sq).real
                  {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
                    let ci := varianceRatioCI
                      (Real.sqrt (sampleVariance 10 xy.1))
                      (Real.sqrt (sampleVariance 10 xy.2)) qlo qhi
                    σ1sq / σ2sq ∈ Set.Icc ci.1 ci.2} = 19 / 20))

/-- 3-5(2)：方差相等未知时两正态总体均值差的 95% 置信区间，包含分位数存在性、
精确观测端点 `(1 / 50 - qt * √(1 / 50), 1 / 50 + qt * √(1 / 50))`、
表值误差界下的数值包络，以及等方差双样本正态模型下的精确 95% 覆盖概率。 -/
abbrev p3_5_2_stmt : Prop :=
  (∃ qt : ℝ, IsQuantile (studentT 18) qt (39 / 40)) ∧
    (∀ qt : ℝ, IsQuantile (studentT 18) qt (39 / 40) →
      meanDiffCIEqualVar 10 10 1.64 1.62 0.2 0.4 qt =
        (1 / 50 - qt * Real.sqrt (1 / 50),
          1 / 50 + qt * Real.sqrt (1 / 50)) ∧
        (|qt - 210 / 100| ≤ 1 / 100 →
          (meanDiffCIEqualVar 10 10 1.64 1.62 0.2 0.4 qt).1 ∈
              Set.Icc (-279 / 1000 : ℝ) (-275 / 1000) ∧
            (meanDiffCIEqualVar 10 10 1.64 1.62 0.2 0.4 qt).2 ∈
              Set.Icc (315 / 1000 : ℝ) (319 / 1000)) ∧
        (∀ (μ1 μ2 σsq : ℝ), 0 < σsq →
          HasPooledMeanDiffPivotLaw 10 10 μ1 μ2 σsq →
            (twoNormalSample 10 10 μ1 σsq μ2 σsq).real
              {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
                let ci := meanDiffCIEqualVar 10 10
                  (sampleMean 10 xy.1) (sampleMean 10 xy.2)
                  (Real.sqrt (sampleVariance 10 xy.1))
                  (Real.sqrt (sampleVariance 10 xy.2)) qt
                μ1 - μ2 ∈ Set.Icc ci.1 ci.2} = 19 / 20))

/-- 第 3-5 题两个小问的合取。 -/
abbrev p3_5_stmt : Prop :=
  p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.final.y2022_fall.p3_5
