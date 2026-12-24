module

public import awesome_exams.ma212.final.y2022_fall.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_7

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-7

原题面：设 $X_1,X_2,\cdots,X_n,\cdots$ 是相互独立的随机变量序列，
且服从参数为 $\lambda=2$ 的泊松分布，则 $\frac1n\sum_{i=1}^n X_i^2$
依概率收敛于 $\underline{\quad\quad\quad}$。

独立计算与答案：$E[X^2]=D[X]+(E[X])^2=2+2^2=6$。
由大数定律，独立同分布 $X_i^2$ 的样本均值依概率收敛于 $6$。
答案为 $6$。

形式化约定：对任意概率空间上相互独立、均服从 $\mathrm{Poisson}(2)$ 的
实值随机变量序列，命题断言 $\frac1n\sum_{i<n}X_i^2$ 依概率收敛于 $6$。
-/

/-- 填空题 2-7：$\mathrm{Poisson}(2)$ 样本平方均值依概率收敛于 $6$。 -/
abbrev p2_7_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i, μ.map (X i) = poissonReal 2) →
    MeasureTheory.TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) =>
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (X i ω) ^ 2)
      Filter.atTop (fun _ => (6 : ℝ))

end

end awesome_exams.ma212.final.y2022_fall.p2_7
