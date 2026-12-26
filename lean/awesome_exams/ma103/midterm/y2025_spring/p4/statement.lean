module

public import awesome_exams.ma103.midterm.y2025_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p4

@[expose] public section

/-!
# MA103 2025 春期中 第四大题

讨论含参数 `λ, μ` 的线性方程组 `A x = (1, λ, 3, μ)ᵀ` 的解的情况：

- (A1) 方程组无解当且仅当 `λ ≠ 0` 或 `μ ≠ 2`；
- (A2) 方程组有无穷多解当且仅当 `λ = 0` 且 `μ = 2`；
- (B) 当 `λ = 0, μ = 2` 时，通解为 `x = xₚ + k₁ v₁ + k₂ v₂ + k₃ v₃`（`k₁, k₂, k₃ ∈ ℝ` 任意）。
-/

/-- (A1) 方程组对任意 `x` 均不成立（无解）当且仅当 `lam ≠ 0 ∨ mu ≠ 2`。 -/
abbrev p4_a1_stmt : Prop :=
  ∀ (lam mu : ℝ),
    (∀ x : Fin 5 → ℝ, matA.mulVec x ≠ vecB lam mu) ↔ (lam ≠ 0 ∨ mu ≠ 2)

/-- (A2) 方程组的解集为无限集（有无穷多解）当且仅当 `lam = 0 ∧ mu = 2`。 -/
abbrev p4_a2_stmt : Prop :=
  ∀ (lam mu : ℝ),
    Set.Infinite {x : Fin 5 → ℝ | matA.mulVec x = vecB lam mu} ↔ (lam = 0 ∧ mu = 2)

/-- (B) 当 `lam = 0, mu = 2` 时，解集恰为特解 `vecXp` 加上齐次解参数族。 -/
abbrev p4_b_stmt : Prop :=
  ∀ x : Fin 5 → ℝ,
    matA.mulVec x = vecB 0 2 ↔
      ∃ k₁ k₂ k₃ : ℝ, x = vecXp + k₁ • vN1 + k₂ • vN2 + k₃ • vN3

end

end awesome_exams.ma103.midterm.y2025_spring.p4
