module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p6

@[expose] public section

/-!
# MA102a 2023 春 期中 第 6 题

题面核对：在 $R^n$（$n\ge2$）中，以原点为心的单位球面 $S^{n-1}$ 表示为
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`。
-/

/-- 第 6-1 题：$R^n$（$n \ge 2$）中以原点为心的单位球面 $S^{n-1}$ 是紧致集。 -/
abbrev p6_1_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- 第 6-2 题：若 $f$ 是 $S^{n-1}$（$n \ge 2$）上的连续函数且不为常数，
则存在实数 $\alpha < \beta$，使得 $f(S^{n-1}) = [\alpha, \beta]$。
这里“不为常数”用球面上存在两点函数值不同表达。 -/
abbrev p6_2_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn f (Metric.sphere 0 1) →
      (∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ≠ f v) →
      ∃ α β : ℝ, α < β ∧ f '' Metric.sphere 0 1 = Set.Icc α β

/-- 第 6 题总命题：6-1 与 6-2 的合取。 -/
abbrev p6_stmt : Prop := p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p6
