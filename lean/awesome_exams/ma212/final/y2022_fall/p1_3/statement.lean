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
选项 (A) 仅期望相同不足以保证收敛（如独立 $N(0, 4^i)$）；
选项 (B) 同一离散分布未必有有限期望，样本均值可能不依概率收敛到任何常数；
选项 (D) 同一连续分布未必有有限期望（如标准柯西分布），样本均值不依概率收敛到任何常数；
选项 (C) 的泊松分布必为独立同分布且有有限期望 $\lambda$。因此正确选项为 **(C)**。

形式化约定：分别形式化四个选项 `optionA`、`optionB`、`optionC`、`optionD`，
总命题 `p1_3_stmt` 断言选项 (C) 恒成立且干扰项 (A)、(B)、(D) 均不成立。
-/

/-- 选项 (A)：独立且具有相同有限数学期望 $m$ 的随机变量序列，
其样本均值必依概率收敛于 $m$。 -/
abbrev optionA : Prop :=
  ∀ (m : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i, Integrable (X i) μ) →
    (∀ i, ∫ ω, X i ω ∂μ = m) →
    MeasureTheory.TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (fun _ => m)

/-- 选项 (B)：独立且服从同一离散分布的随机变量序列，
其样本均值必依概率收敛于某个实常数 $c$。 -/
abbrev optionB : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    IsDiscreteMeasure ν →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      ProbabilityTheory.iIndepFun X μ →
      (∀ i, μ.map (X i) = ν) →
      ∃ c : ℝ, MeasureTheory.TendstoInMeasure μ
        (fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω)
        Filter.atTop (fun _ => c)

/-- 选项 (C)（正确选项）：独立同分布 $\mathrm{Poisson}(\lambda)$ 随机变量序列的
样本均值依概率收敛于 $\lambda$。 -/
abbrev optionC : Prop :=
  ∀ (lam : ℝ≥0) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i, μ.map (X i) = poissonReal lam) →
    MeasureTheory.TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (fun _ => (lam : ℝ))

/-- 选项 (D)：独立且服从同一连续型分布的随机变量序列，
其样本均值必依概率收敛于某个实常数 $c$。 -/
abbrev optionD : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    HasContinuousDensity ν →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      ProbabilityTheory.iIndepFun X μ →
      (∀ i, μ.map (X i) = ν) →
      ∃ c : ℝ, MeasureTheory.TendstoInMeasure μ
        (fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω)
        Filter.atTop (fun _ => c)

/-- 选择题 1-3（正确选项 C）：选项 (C) 成立，且 (A)、(B)、(D) 均不成立。 -/
abbrev p1_3_stmt : Prop :=
  optionC ∧ ¬ optionA ∧ ¬ optionB ∧ ¬ optionD

end

end awesome_exams.ma212.final.y2022_fall.p1_3
