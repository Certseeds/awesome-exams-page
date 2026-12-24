module

public import awesome_exams.ma212.final.y2022_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_3

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-3

原题面：设随机变量 $X_1,X_2,\cdots,X_n$ 互相独立，则根据辛钦大数定律，
当 $X_1,X_2,\cdots,X_n$ 满足以下哪个条件时，$\frac1n\sum_{i=1}^n X_i$
会依概率收敛于其共同的数学期望。
- (A) 有相同的数学期望；
- (B) 服从同一离散分布；
- (C) 服从同一泊松分布；
- (D) 服从同一连续分布。

独立分析与答案：辛钦大数定律的条件为独立同分布且期望存在有限。
选项 (A) 不足；选项 (B)(D) 中分布未必有有限期望；选项 (C) 的泊松分布
必为独立同分布且有有限期望。因此正确选项为 **(C)**。

形式化约定：对任意 $\lambda\ge 0$ 与任意概率空间上相互独立、均服从
$\mathrm{Poisson}(\lambda)$ 的实值随机变量序列，断言前 $n$ 项均值依概率收敛于
$\lambda$；依概率收敛表述为 Mathlib 的 `TendstoInMeasure`。
-/

/-- 选择题 1-3（正确选项 C）：
独立同分布 $\mathrm{Poisson}(\lambda)$ 随机变量序列的样本均值依概率收敛于 $\lambda$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (lam : ℝ≥0) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i, μ.map (X i) = poissonReal lam) →
    MeasureTheory.TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (fun _ => (lam : ℝ))

end

end awesome_exams.ma212.final.y2022_fall.p1_3
