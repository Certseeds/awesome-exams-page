module

public import awesome_exams.ma103.final.y2022_fall.p4.defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p4

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 第四题

设 `α, θ ∈ (0, π/2)`，
`A_n = R(θ)^n diag(9,4) R(-α)^n`。

- (A) `R(θ)^n = R(nθ)`、`R(-α)^n = R(-nα) = R(nα)ᵀ`，故 `A_n` 的闭式见 `AnClosed`，
  等价于 `A_n = R(nθ) diag(9,4) R(nα)ᵀ`。
- (B) 因 `R(nθ)`、`R(nα)` 正交且 `diag(9,4)` 的对角元 `9,4` 非负，
  `A_n = R(nθ) diag(9,4) R(nα)ᵀ` 即是一个 SVD，奇异值为 `9, 4`。
- (C) `A_1 = R(θ) diag(9,4) R(-α)` 对称当且仅当 `sin(α-θ) = 0`；
  在 `α, θ ∈ (0, π/2)` 内等价于 `α = θ`。
- (D) 若 `A_1` 对称则 `α = θ`，此时 `A_n = R(nθ) diag(9,4) R(nθ)ᵀ`，
  与正定对角矩阵 `diag(9,4)` 正交合同，故对一切 `n ≥ 1` 正定。
-/

/-- 4(A) 题：对任意 `n ≥ 1` 与 `α, θ ∈ (0, π/2)`，`A_n` 等于闭式矩阵 `AnClosed`。 -/
abbrev p4_a_stmt : Prop :=
  ∀ (n : ℕ) (θ α : ℝ),
    1 ≤ n →
    InFirstQuadrant θ →
    InFirstQuadrant α →
    An n θ α = AnClosed n θ α

/-- 4(B) 题：对每个 `n ≥ 1`，`A_n = R(nθ) diag(9,4) R(nα)ᵀ` 给出一个 SVD，
奇异值为 `9, 4`。 -/
abbrev p4_b_stmt : Prop :=
  ∀ (n : ℕ) (θ α : ℝ),
    1 ≤ n →
    InFirstQuadrant θ →
    InFirstQuadrant α →
    IsSVD2 (An n θ α) (rot ((n : ℝ) * θ)) (rot ((n : ℝ) * α)) ![9, 4]

/-- 4(C) 题：对 `α, θ ∈ (0, π/2)`，`A_1` 对称当且仅当 `α = θ`。 -/
abbrev p4_c_stmt : Prop :=
  ∀ θ α : ℝ,
    InFirstQuadrant θ →
    InFirstQuadrant α →
    ((An 1 θ α)ᵀ = An 1 θ α ↔ α = θ)

/-- 4(D) 题：若 `A_1` 对称，则对一切 `n ≥ 1`，`A_n` 是正定矩阵。 -/
abbrev p4_d_stmt : Prop :=
  ∀ θ α : ℝ,
    InFirstQuadrant θ →
    InFirstQuadrant α →
    (An 1 θ α)ᵀ = An 1 θ α →
    ∀ n : ℕ, 1 ≤ n → (An n θ α).PosDef

/-- 第四题整体命题：(A)、(B)、(C)、(D) 四小问的合取。 -/
abbrev p4_stmt : Prop :=
  p4_a_stmt ∧ p4_b_stmt ∧ p4_c_stmt ∧ p4_d_stmt

end

end awesome_exams.ma103.final.y2022_fall.p4
