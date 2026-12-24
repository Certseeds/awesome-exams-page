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
(A) 只要求期望相同，不足以推出同分布；(B) 同一离散分布未必有有限期望；
(D) 同一连续分布也未必有有限期望（如柯西分布）。选项 (C) 的泊松分布
必为独立同分布且有有限期望，满足辛钦大数定律的条件。故正确选项为 **C**。

独立计算：若 $X_i\stackrel{\mathrm{iid}}{\sim}\mathrm{Poisson}(\lambda)$，
则 $\mathbb E[X_i]=\lambda$，由大数定律样本均值依概率收敛于 $\lambda$。

形式化约定：泊松分布使用 Mathlib 的 `ProbabilityTheory.poissonMeasure`
并映入 $\mathbb R$；独立同分布用 `iIndepFun` 与推前测度相等表示；
依概率收敛使用 `MeasureTheory.TendstoInMeasure`（在概率测度下即依测度收敛）。
-/

/-- 参数为 $\lambda$ 的泊松分布在 $\mathbb R$ 上的推前测度（将自然数取值强制转换为实数）。 -/
noncomputable def poissonReal (lam : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure lam).map (Nat.cast : ℕ → ℝ)

end

end awesome_exams.ma212.final.y2022_fall.p1_3
