module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-3 的给定概念

原题面：设随机变量 $X_1,X_2,\cdots,X_n$ 互相独立，则根据辛钦大数定律，
当 $X_1,X_2,\cdots,X_n$ 满足以下哪个条件时，$\frac1n\sum_{i=1}^n X_i$
会依概率收敛于其共同的数学期望。
选项：
- (A) 有相同的数学期望；
- (B) 服从同一离散分布；
- (C) 服从同一泊松分布；
- (D) 服从同一连续分布。

分析：
辛钦大数定律要求随机变量独立同分布且具有有限数学期望。
- (A) 只要求期望相同但不同分布，反例：独立高斯序列 $X_i\sim N(0, 4^i)$，
  均有数学期望 $0$，但 $\bar X_n$ 方差恒 $\ge 1$，不依概率收敛于 $0$；
- (B) 同一离散分布未必有有限期望，反例：取 $P(X_i=2^k)=2^{-(k+1)}\ (k\ge 0)$，
  其样本均值不依概率收敛到任何常数；
- (C) 泊松分布必为独立同分布且有有限期望 $\lambda$，满足辛钦大数定律的条件；
- (D) 同一连续分布未必有有限期望，反例：标准柯西分布 `cauchyMeasure 0 1`，
  其样本均值不依概率收敛到任何常数。
故正确选项为 **C**。

形式化约定：泊松分布使用 Mathlib 的 `ProbabilityTheory.poissonMeasure`
并映入 $\mathbb R$；离散分布用 `IsDiscreteMeasure`（支撑于某可数集）表示；
连续型分布用 `HasContinuousDensity`（对 Lebesgue 测度有非负可测密度函数）表示；
独立同分布用 `iIndepFun` 与推前测度相等表示；依概率收敛使用
`MeasureTheory.TendstoInMeasure`。
-/

/-- 参数为 $\lambda$ 的泊松分布在 $\mathbb R$ 上的推前测度（将自然数取值强制转换为实数）。 -/
noncomputable def poissonReal (lam : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure lam).map (Nat.cast : ℕ → ℝ)

/-- 实直线上的离散分布：存在可数集 $S\subseteq\mathbb R$ 使得 $\nu(S^c)=0$。 -/
def IsDiscreteMeasure (ν : Measure ℝ) : Prop :=
  ∃ S : Set ℝ, S.Countable ∧ ν Sᶜ = 0

/-- 实直线上的连续型分布：存在非负可测密度函数 $f:\mathbb R\to\mathbb R$
使得 $\nu$ 等于以 $f$ 为密度关于 Lebesgue 测度的绝对连续测度。 -/
def HasContinuousDensity (ν : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
    ν = MeasureTheory.volume.withDensity (fun x : ℝ => ENNReal.ofReal (f x))

end

end awesome_exams.ma212.final.y2022_fall.p1_3
