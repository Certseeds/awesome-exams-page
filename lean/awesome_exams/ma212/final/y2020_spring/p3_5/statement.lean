module

public import awesome_exams.ma212.final.y2020_spring.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_5

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 问答题 3-5（修订版）

原题面：设某机器生产的零件长度（单位: cm）$X\sim N(\mu,\sigma^2)$，
今抽取容量为 16 的样本，测得样本均值 $\bar x=10$，样本方差 $s^2=0.16$。
(1) 求 $\mu$ 的置信度为 0.95 的置信区间；
(2) 检验假设 $H_0:\sigma^2\le0.1$（显著性水平为 0.05）。

(附注) $U_{0.95}=1.645,\ U_{0.975}=1.96$；
$t_{0.95}(16)=1.746,\ t_{0.95}(15)=1.753,\ t_{0.975}(15)=2.132$；
$\chi^2_{0.95}(16)=26.296,\ \chi^2_{0.95}(15)=24.996,\ \chi^2_{0.975}(15)=27.488$
（均为下分位点）。

## 严格统计模型与独立核算

设 $X_1,\dots,X_n$ 独立同分布于 $N(\mu,\sigma^2)$（乘积测度
`normalSample35 n μ σ2`），样本均值 $\bar X$、样本方差
$S^2=\frac1{n-1}\sum_i(X_i-\bar X)^2$ 分别由 `sampleMean35`、`sampleVariance35`
给出。题面 $s^2=0.16$ 为标准无偏样本方差（分母 $n-1=15$），
与附注中自由度 15 的 $t$ 及 $\chi^2$ 分位点一致。

### (1) 置信区间与覆盖率

枢轴量
$$
T=\frac{\bar X-\mu}{S/\sqrt n}\sim t(n-1).
$$
设 $q_t$ 是 $t(15)$ 的**精确** $0.975$ 下分位数（`IsT15Quantile975 q_t`；
真实值约为 $2.1314495$，附注的 $2.132$ 为表值近似，满足 $|q_t-2.132|\le 0.001$）。
由于 $t$ 分布关于 $0$ 对称，
$$
P\left(-q_t\le T\le q_t\right)=P(T\le q_t)-P(T\le -q_t)
=0.975-0.025=0.95.
$$
因此 $\mu$ 的 0.95 双侧闭置信区间为
$$
\left[\bar x-q_t\frac{s}{\sqrt n},\ \bar x+q_t\frac{s}{\sqrt n}\right],
$$
其覆盖率对任意 $\mu\in\mathbb R,\ \sigma^2>0$ 为 0.95。
对本题数据 $n=16,\ \bar x=10,\ s=\sqrt{0.16}=0.4$：
$q_t\frac{0.4}{4}=\frac{q_t}{10}$，故精确闭区间为
$\left[10-\frac{q_t}{10},\ 10+\frac{q_t}{10}\right]$。
当 $q_t$ 满足真实表值误差界 $|q_t-2.132|\le 0.001$ 时，
精确区间端点落在数值包络 $[9.7867,9.7869]$ 与 $[10.2131,10.2133]$ 内
（用精确 $q_t\approx2.1314495$ 得约 $[9.78686,10.21314]$）；
代入题面附注表值 $2.132$ 直接得到闭区间 $[9.7868,10.2132]$。
形式化命题同时给出附注表值代入结果、精确分位数 $q_t$ 的符号表达式、
95% 覆盖率及误差界下的端点数值包络，不把 $2.132$ 当作精确分位数。

### (2) 方差检验

对 $H_0:\sigma^2\le0.1$ 作上侧检验（备择 $\sigma^2>0.1$），
在零假设边界 $\sigma^2=0.1$ 下统计量
$$
\chi^2=\frac{(n-1)S^2}{\sigma_0^2}=\frac{15S^2}{0.1}\sim\chi^2(15).
$$
由样本值 $s^2=0.16$ 得
$$
\chi^2_{\mathrm{obs}}=\frac{15\times0.16}{0.1}=24.
$$
设 $q_\chi$ 为 $\chi^2(15)$ 的**精确** $0.95$ 下分位数
（`IsChiSquare15Quantile95 q_chi`；真实值约为 $24.9957901$）。
当 $q_\chi$ 满足题面表值的显式近似条件
$|q_\chi-24.996|\le0.001$ 时（真实精确值满足此条件），有 $q_\chi>24$；
拒绝域为 $q_\chi<\chi^2$，故观测值 $24$ 未落入拒绝域，不拒绝 $H_0$。
并且对任意未知总体均值 $\mu\in\mathbb R$ 与复合零假设任意 $0<\sigma^2\le0.1$，
给定标准 $\chi^2$ 枢轴抽样分布前提，上侧拒绝概率不超过显著性水平 $0.05$。
附注中的 $2.132$ 与 $24.996$ 在形式化中均仅作为表值代入或显式近似条件，
不作为精确分位数定义。

答案：(1) 精确闭置信区间为
$[\bar x-q_t s/\sqrt n,\ \bar x+q_t s/\sqrt n]=[10-q_t/10,\ 10+q_t/10]$，覆盖率 0.95；
按附注表值 $t_{0.975}(15)=2.132$ 得 $[9.7868,10.2132]$
（精确分位数端点位于 $[9.7867,9.7869]$ 与 $[10.2131,10.2133]$ 内，
约为 $[9.78686,10.21314]$）；
(2) $\chi^2=24<q_\chi$（精确 $q_\chi\approx24.99579$），不拒绝 $H_0$。
-/

/-- 第 3-5(1) 题：给定容量 16、样本均值 10、样本方差 0.16，样本标准差为 0.4；
代入附注表值 $t_{0.975}(15)=2.132$ 得闭置信区间 $[9.7868,10.2132]$；
对 $t(15)$ 的任意精确 $0.975$ 下分位数 $q_t$，精确闭置信区间为
$[10-q_t/10,\ 10+q_t/10]$，满足真实误差界 $|q_t-2.132|\le 10^{-3}$ 时
端点落在 $[9.7867,9.7869]$ 与 $[10.2131,10.2133]$ 内，
且在标准 $t$ 枢轴抽样分布前提下该随机区间覆盖真值 $\mu$ 的概率为 $0.95$。 -/
abbrev p3_5_1_stmt : Prop :=
  Real.sqrt sampleVar35 = 4 / 10 ∧
    confidenceInterval35 sampleSize35 xbar35 (Real.sqrt sampleVar35) (2132 / 1000) =
      Set.Icc (97868 / 10000) (102132 / 10000) ∧
    ∀ (q_t : ℝ), IsQuantile (studentTMeasure35 15) (39 / 40) q_t →
      (confidenceInterval35 sampleSize35 xbar35 (Real.sqrt sampleVar35) q_t =
          Set.Icc (xbar35 - q_t / 10) (xbar35 + q_t / 10)) ∧
        (|q_t - 2132 / 1000| ≤ 1 / 1000 →
          (xbar35 - q_t / 10 ∈ Set.Icc (97867 / 10000) (97869 / 10000)) ∧
            (xbar35 + q_t / 10 ∈ Set.Icc (102131 / 10000) (102133 / 10000))) ∧
        (∀ (μ σ2 : ℝ), 0 < σ2 →
          StudentTPivotHasLaw35 sampleSize35 μ σ2 →
            (normalSample35 sampleSize35 μ σ2).real
              {x : Fin sampleSize35 → ℝ |
                μ ∈ confidenceInterval35 sampleSize35
                  (sampleMean35 sampleSize35 x)
                  (Real.sqrt (sampleVariance35 sampleSize35 x)) q_t} = 19 / 20)

/-- 第 3-5(2) 题：观测检验统计量等于 24；对 $\chi^2(15)$ 的任意精确
0.95 下分位数 $q_\chi$（满足题面表值近似条件 $|q_\chi-24.996|\le10^{-3}$），
观测值不落入拒绝域 $q_\chi<\chi^2$；且对任意未知总体均值 $\mu\in\mathbb R$
与满足 $H_0:\sigma^2\le0.1$ 的 $\sigma^2>0$，给定标准 $\chi^2$ 枢轴抽样分布前提，
上侧拒绝概率不超过 $0.05$。 -/
abbrev p3_5_2_stmt : Prop :=
  observedChiSquare35 = 24 ∧
    ∀ (q_chi : ℝ), IsQuantile (chiSquareMeasure35 15) (19 / 20) q_chi →
      |q_chi - 24996 / 1000| ≤ 1 / 1000 →
        (¬ rejectVarianceUpperFromVar35 q_chi sampleVar35) ∧
          (∀ (μ σ2 : ℝ), 0 < σ2 → H0Variance35 σ2 →
            ChiSquarePivotHasLaw35 sampleSize35 μ σ2 →
              (normalSample35 sampleSize35 μ σ2).real
                {x : Fin sampleSize35 → ℝ | rejectVarianceUpper35 q_chi x} ≤
                1 / 20)

/-- 第 3-5 题总命题：两个小问结论的合取。 -/
abbrev p3_5_stmt : Prop :=
  p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.final.y2020_spring.p3_5
