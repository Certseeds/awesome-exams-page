module

public import awesome_exams.ma212.final.y2023_spring.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-5

原题面：设某机床加工的零件长度 $X\sim N(\mu,\sigma^2)$，今抽查 $16$ 个零件长度
（单位：mm），测得样本均值和样本方差 $\bar x=12$、$s^2=4$。
(1) 求 $\sigma^2$ 的置信度为 $95\%$ 的置信区间（精确到小数点后两位）；
(2) 在 $5\%$ 显著性水平下，能否认为该机床加工的零件长度为 $13$ mm。

独立计算：
(1) 枢轴量 $\frac{(n-1)S^2}{\sigma^2}\sim\chi^2_{15}$。取
$\chi^2_{0.975}(15)=27.49$、$\chi^2_{0.025}(15)=6.26$（题给分位数表），
$$\left[\frac{15s^2}{\chi^2_{0.975}(15)},\frac{15s^2}{\chi^2_{0.025}(15)}\right]
=\left[\frac{60}{27.49},\frac{60}{6.26}\right]
\approx[2.18,\ 9.58].$$
(2) $H_0:\mu=13$ 对 $H_1:\mu\ne13$，$\alpha=0.05$。
$$t=\frac{\bar x-13}{s/\sqrt n}=\frac{12-13}{\sqrt4/\sqrt{16}}=-2.$$
双侧临界值 $t_{0.975}(15)=2.13$，$|t|=2<2.13$，故不拒绝 $H_0$，
可以认为零件长度为 $13$ mm。

形式化说明：表格分位数 $27.49,6.26,2.13$ 为四舍五入值；Lean 命题用严格分位数
`chiSquareQuantile35`、`studentTQuantile35` 表述区间与检验，并在注释中记录
按题给表格计算的小数结果。
-/

/-- 3-5(1)：由 $n=16,\ s^2=4$ 给出的置信区间端点为
$60/\chi^2_{0.975}(15)$ 与 $60/\chi^2_{0.025}(15)$，且该枢轴区间是精确覆盖率
$95\%$ 的置信区间。 -/
abbrev p3_5_1_stmt : Prop :=
  ciObservedLower35 = (15 : ℝ) * 4 / chiSquareQuantile35 15 (39 / 40) ∧
    ciObservedUpper35 = (15 : ℝ) * 4 / chiSquareQuantile35 15 (1 / 40) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μ σ : ℝ) (_hσ : 0 < σ) (X : Fin 16 → Ω → ℝ),
        (∀ i : Fin 16,
          HasLaw (X i) (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) →
        iIndepFun X P →
        P.real {ω : Ω |
            ciLowerStat35 (fun i : Fin 16 => X i ω) ≤ σ ^ 2 ∧
              σ ^ 2 ≤ ciUpperStat35 (fun i : Fin 16 => X i ω)} = 19 / 20)

/-- 3-5(2)：观测 $t$ 统计量等于 $-2$，且 $5\%$ 双侧 $t$ 检验不拒绝
$H_0:\mu=13$。 -/
abbrev p3_5_2_stmt : Prop :=
  tObserved35 = -2 ∧ ¬ RejectMean13_35 tObserved35

/-- 第 3-5 题：两个小问的结论同时成立。 -/
abbrev p3_5_stmt : Prop := p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.final.y2023_spring.p3_5
