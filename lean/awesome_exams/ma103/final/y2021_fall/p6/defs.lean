module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p6

open scoped Interval

@[expose] public section

/-- `P_2(ℝ)`：次数不超过 `2` 的实多项式空间。 -/
noncomputable def P2 : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLE ℝ (2 : WithBot ℕ)

/-- `P_1(ℝ)`：次数不超过 `1` 的实多项式空间。 -/
noncomputable def P1 : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLE ℝ (1 : WithBot ℕ)

/-- 第 6 题中的积分内积 `⟨f, g⟩ = ∫_{-1}^1 f(x) g(x) dx`。 -/
noncomputable def polyInner (f g : Polynomial ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f.eval x * g.eval x

/-- 平方 `L²` 积分 `∫_{-1}^1 f(x)^2 dx`，用于 6-b。 -/
noncomputable def polyL2Sq (f : Polynomial ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (f.eval x) ^ 2

/-- 多项式空间上关于 `polyInner` 的标准正交基判定：每个基向量属于 `S`，
两两正交、自身范数为 `1`，且张成整个 `S`。 -/
def IsOrthonormalBasis {ι : Type*} [Fintype ι]
    (inner : Polynomial ℝ → Polynomial ℝ → ℝ)
    (v : ι → Polynomial ℝ) (S : Submodule ℝ (Polynomial ℝ)) : Prop :=
  (∀ i, v i ∈ S) ∧
    (∀ i, inner (v i) (v i) = 1) ∧
    (∀ i j, i ≠ j → inner (v i) (v j) = 0) ∧
    (∀ p ∈ S, ∃ c : ι → ℝ, p = ∑ i, c i • v i)

/-- 6-a 中 `P₂(ℝ)` 的第一个归一化 Legendre 基向量 `√(5/8)(3x² - 1)`。 -/
noncomputable def p6v1 : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (5 / 8)) *
    (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))

/-- 6-a 中 `P₂(ℝ)` 的第二个归一化 Legendre 基向量 `√(3/2) x`。 -/
noncomputable def p6v2 : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X

/-- 6-a 中 `P₂(ℝ)` 的第三个归一化 Legendre 基向量 `1/√2`。 -/
noncomputable def p6v3 : Polynomial ℝ :=
  Polynomial.C (1 / Real.sqrt 2)

/-- 6-a 中 `P₁(ℝ)` 的第一个基向量 `√(3/2) x`（与 `p6v2` 相同多项式）。 -/
noncomputable def p6u1 : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X

/-- 6-a 中 `P₁(ℝ)` 的第二个基向量 `1/√2`（与 `p6v3` 相同多项式）。 -/
noncomputable def p6u2 : Polynomial ℝ :=
  Polynomial.C (1 / Real.sqrt 2)

/-- `P₂(ℝ)` 的候选标准正交基 `{√(5/8)(3x²-1), √(3/2)x, 1/√2}`。 -/
noncomputable def p6V : Fin 3 → Polynomial ℝ := ![p6v1, p6v2, p6v3]

/-- `P₁(ℝ)` 的候选标准正交基 `{√(3/2)x, 1/√2}`。 -/
noncomputable def p6U : Fin 2 → Polynomial ℝ := ![p6u1, p6u2]

/-- 6-b 中的最佳逼近多项式 `p(x) = (3/7)x`。 -/
noncomputable def p6bPoly : Polynomial ℝ :=
  Polynomial.C (3 / 7 : ℝ) * Polynomial.X

/-- 微分算子 `f ↦ f'`（在 `P₂(ℝ)` 上取值于 `P₁(ℝ)`）。 -/
noncomputable def T6 : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
  Polynomial.derivative

/-- 6-c 中的第一个奇异值 `σ₁ = √15`。 -/
noncomputable def sigma1 : ℝ := Real.sqrt 15

/-- 6-c 中的第二个奇异值 `σ₂ = √3`。 -/
noncomputable def sigma2 : ℝ := Real.sqrt 3

end

end awesome_exams.ma103.final.y2021_fall.p6
