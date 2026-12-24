module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-3 的给定对象

题面：设随机变量 $X$ 服从参数为 $\lambda$ 的泊松分布，若
$E[(X-1)(X+3)]=1$，则 $\lambda=\underline{\quad\quad\quad}$。

`poissonMoment23 lam` 是按 Mathlib 泊松测度 `ProbabilityTheory.poissonMeasure lam`
计算的 $E[(X-1)(X+3)]$，其中 $X$ 取自然数值。
-/

/-- 参数为 `lam` 的泊松随机变量下 $(X-1)(X+3)$ 的期望。 -/
noncomputable def poissonMoment23 (lam : ℝ≥0) : ℝ :=
  ∫ n : ℕ, (((n : ℝ) - 1) * ((n : ℝ) + 3)) ∂(poissonMeasure lam)

end

end awesome_exams.ma212.final.y2023_spring.p2_3
