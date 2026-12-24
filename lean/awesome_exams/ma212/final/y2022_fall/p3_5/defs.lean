module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_5

open MeasureTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-5 的给定概念

原题面：假设人体身高服从正态分布，今抽测甲、乙两地区 18 岁~25 岁女青年
身高的数据如下：甲地区抽取 $10$ 名，样本均值 $1.64$ m，样本标准差 $0.2$ m；
乙地区抽取 $10$ 名，样本均值 $1.62$ m，样本标准差 $0.4$ m。
(1) 求两正态总体方差比的置信水平为 $95\%$ 的置信区间；
(2) 假设甲地区和乙地区女青年身高的方差相等且未知，求两正态总体均值差的
置信水平为 $95\%$ 的置信区间。

附表给出 $F_{0.975}(9,9)=4.03$，$t_{0.975}(18)=2.10$。

独立计算：
- (1) 取 $n_1=n_2=10$，$s_1^2=0.04,\ s_2^2=0.16$，故 $s_1^2/s_2^2=1/4$。
  枢轴量 $\frac{s_1^2/\sigma_1^2}{s_2^2/\sigma_2^2}\sim F(9,9)$。
  设 $q_{0.025},q_{0.975}$ 分别为 $F(9,9)$ 的 $0.025,0.975$ 分位数；
  由 $F(9,9)$ 的倒数对称性 $q_{0.025}q_{0.975}=1$。于是
  $$95\%\text{ 置信区间为}\quad
  \left(\frac{s_1^2/s_2^2}{q_{0.975}},
        \frac{s_1^2/s_2^2}{q_{0.025}}\right)
  =\left(\frac{1}{4q_{0.975}},\ \frac{q_{0.975}}4\right).$$
  代入附表近似值 $q_{0.975}\approx4.03$ 得近似区间
  $(0.25/4.03,\ 0.25\cdot4.03)\approx(0.0620,\ 1.0075)$。
- (2) 方差相等但未知，合并样本方差
  $$s_p^2=\frac{(n_1-1)s_1^2+(n_2-1)s_2^2}{n_1+n_2-2}
  =\frac{9(0.04)+9(0.16)}{18}=0.1.$$
  枢轴量 $\frac{\bar X-\bar Y-(\mu_1-\mu_2)}
  {s_p\sqrt{1/n_1+1/n_2}}\sim t(18)$，标准误
  $s_p\sqrt{1/10+1/10}=\sqrt{0.1\cdot0.2}=\sqrt{1/50}$。
  故 95% 置信区间为
  $$(\bar x-\bar y-q_{0.975}(18)\sqrt{1/50},\
    \bar x-\bar y+q_{0.975}(18)\sqrt{1/50}).$$
  代入 $\bar x-\bar y=0.02$ 与 $q_{0.975}(18)\approx2.10$ 得近似
  $(0.02-2.10/\sqrt{50},\ 0.02+2.10/\sqrt{50})
  \approx(-0.277,\ 0.317)$。

形式化约定：Mathlib 未提供 $t$ 分布与 $F$ 分布，故用显式密度严格定义
`studentT`、`fisherF`；`IsQuantile μ q p` 表示 `cdf μ q = p`；
`varianceRatioCI` 与 `meanDiffCIEqualVar` 分别是方差比与等方差均值差的
标准置信区间端点公式（其中 `qlo`,`qhi` 为下、上分位数）。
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

/-- 自由度为 `(d1,d2)` 的 $F$ 分布密度函数。 -/
noncomputable def fisherFPDF (d1 d2 : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma (((d1 : ℝ) + (d2 : ℝ)) / 2) /
        (Real.Gamma ((d1 : ℝ) / 2) * Real.Gamma ((d2 : ℝ) / 2)) *
      Real.rpow ((d1 : ℝ) / (d2 : ℝ)) ((d1 : ℝ) / 2) *
      Real.rpow x ((d1 : ℝ) / 2 - 1) *
      Real.rpow (1 + ((d1 : ℝ) / (d2 : ℝ)) * x)
        (-((d1 : ℝ) + (d2 : ℝ)) / 2)
  else 0

/-- 自由度为 `(d1,d2)` 的 $F$ 分布测度。 -/
noncomputable def fisherF (d1 d2 : ℕ) : Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (fisherFPDF d1 d2 x))

/-- `q` 是分布 `μ` 的 `p` 分位数，即 $F_\mu(q)=p$。 -/
def IsQuantile (μ : Measure ℝ) (q p : ℝ) : Prop :=
  ProbabilityTheory.cdf μ q = p

/-- 方差比的置信区间端点公式（给定下、上分位数 `qlo`,`qhi`）。 -/
noncomputable def varianceRatioCI
    (s1 s2 qlo qhi : ℝ) : ℝ × ℝ :=
  ((s1 ^ 2 / s2 ^ 2) / qhi, (s1 ^ 2 / s2 ^ 2) / qlo)

/-- 两正态总体方差相等未知时均值差的置信区间端点公式
（合并样本方差、自由度 $n_1+n_2-2$，`qt` 为 $t$ 分位数）。 -/
noncomputable def meanDiffCIEqualVar
    (n1 n2 : ℕ) (m1 m2 s1 s2 qt : ℝ) : ℝ × ℝ :=
  let sp2 : ℝ :=
    (((n1 : ℝ) - 1) * s1 ^ 2 + ((n2 : ℝ) - 1) * s2 ^ 2) /
      ((n1 : ℝ) + (n2 : ℝ) - 2)
  let se : ℝ :=
    Real.sqrt (sp2 * (1 / (n1 : ℝ) + 1 / (n2 : ℝ)))
  (m1 - m2 - qt * se, m1 - m2 + qt * se)

end

end awesome_exams.ma212.final.y2022_fall.p3_5
