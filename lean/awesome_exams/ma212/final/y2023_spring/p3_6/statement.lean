module

public import awesome_exams.ma212.final.y2023_spring.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-6

原题面：根据数据显示用旧安眠药 A 时平均睡眠时间为 $20.8$ 小时，标准差为
$1.6$ 小时。今有一种新安眠药 B，据说在一定剂量下能达到新的疗效：比旧安眠药
A 的睡眠时间多于 $3$ 小时。为了验证这个说法是否正确，今收集到一组使用新安眠药
B 的睡眠时间为：$22.7,23.7,24.7,25.7$（小时）。请问：从这组数据能否说明新安眠药
B 达到了新的疗效？（假定睡眠时间服从正态分布，$\alpha=0.05$）

独立计算：B 的样本均值
$$\bar x=\frac{22.7+23.7+24.7+25.7}{4}=24.2.$$
（样本方差为 $s^2=5/3$。）说法“比 A 多睡多于 $3$ 小时”对应
$\mu_B>20.8+3=23.8$。取已知标准差 $\sigma=1.6$，$n=4$，则
$$z=\frac{\bar x-23.8}{\sigma/\sqrt n}
=\frac{24.2-23.8}{1.6/2}=\frac{0.4}{0.8}=0.5.$$
单侧 $\alpha=0.05$ 的临界值为标准正态 $0.95$ 分位数
$U_{0.95}\approx1.65$（题给分位数表），$z=0.5<1.65$，故不拒绝 $H_0$，
不能说明新药 B 达到了“多睡 $3$ 小时”的疗效。
（若改用 B 的样本标准差 $s=\sqrt{5/3}$ 作 $t$ 检验，自由度为 $3$，统计量约
$0.62$，临界值 $t_{0.95}(3)\approx2.353$，结论同样是不拒绝。）

形式化说明：命题用精确标准正态分位数定义临界值，表格值 $1.65$ 为其近似。
-/

/-- 3-6 题：B 的样本均值为 $121/5$，$Z$ 统计量为 $1/2$，单侧 $5\%$ 检验不拒绝
原假设 $H_0:\mu\le 119/5$；且在 $4$ 个独立同分布 $N(\mu,(8/5)^2)$ 样本下，
边界 $\mu=119/5$ 时 $Z$ 严格服从标准正态分布 $N(0,1)$，复合原假设
$H_0:\mu\le 119/5$ 下拒绝概率处处不超过 $1/20$ 并在边界处精确等于 $1/20$。 -/
abbrev p3_6_stmt : Prop :=
  sampleMean36 data36 = 121 / 5 ∧
    zObserved36 = 1 / 2 ∧
    ¬ RejectClaim36 zObserved36 ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μ : ℝ) (X : Fin 4 → Ω → ℝ),
        (∀ i : Fin 4,
          HasLaw (X i) (gaussianReal μ (Real.toNNReal ((8 / 5 : ℝ) ^ 2))) P) →
        iIndepFun X P →
        (μ = 119 / 5 →
          HasLaw (fun ω : Ω => zStat36 (fun i : Fin 4 => X i ω))
            (gaussianReal 0 1) P) ∧
        (μ ≤ 119 / 5 →
          P.real {ω : Ω | RejectClaim36 (zStat36 (fun i : Fin 4 => X i ω))} ≤ 1 / 20) ∧
        (μ = 119 / 5 →
          P.real {ω : Ω | RejectClaim36 (zStat36 (fun i : Fin 4 => X i ω))} = 1 / 20))

end

end awesome_exams.ma212.final.y2023_spring.p3_6
