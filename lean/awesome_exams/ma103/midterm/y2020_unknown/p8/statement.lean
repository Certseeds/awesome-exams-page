module

public import awesome_exams.ma103.midterm.y2020_unknown.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p8

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第八大题命题

设 `A` 为 `3 × 3` 实矩阵，满足 `rank(A) = 2` 且 `A³ = 0`。
- (A) 证明 `rank(A²) = 1`；
- (B) 对非零向量 `α₁` 满足 `A α₁ = 0`，证明存在 `α₂, α₃` 使
  `A α₂ = α₁` 且 `A² α₃ = α₁`；
- (C) 对任意满足上述条件的 `α₂, α₃`（其中 `α₁ ≠ 0`、`A α₁ = 0`），
  证明向量族 `![α₁, α₂, α₃]` 在 `ℝ` 上线性无关。
-/

/-- 8-(A) 命题：若 `rank A = 2` 且 `A ^ 3 = 0`，则 `rank (A ^ 2) = 1`。 -/
abbrev p8_1_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, rankTwoCubeZero A → Matrix.rank (A ^ 2) = 1

/-- 8-(B) 命题：存在 `a2, a3` 使得 `A a2 = a1` 且 `A ^ 2 a3 = a1`。 -/
abbrev p8_2_stmt : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℝ), rankTwoCubeZero A →
    ∀ a1 : Fin 3 → ℝ, a1 ≠ 0 → A *ᵥ a1 = 0 →
      ∃ a2 a3 : Fin 3 → ℝ, A *ᵥ a2 = a1 ∧ (A ^ 2) *ᵥ a3 = a1

/-- 8-(C) 命题：满足条件的向量族 `![a1, a2, a3]` 线性无关。 -/
abbrev p8_3_stmt : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℝ), rankTwoCubeZero A →
    ∀ a1 a2 a3 : Fin 3 → ℝ,
      a1 ≠ 0 → A *ᵥ a1 = 0 → A *ᵥ a2 = a1 →
        (A ^ 2) *ᵥ a3 = a1 → LinearIndependent ℝ ![a1, a2, a3]

/-- 第八大题总命题：8-(A)、8-(B)、8-(C) 的合取。 -/
abbrev p8_stmt : Prop := p8_1_stmt ∧ p8_2_stmt ∧ p8_3_stmt

end

end awesome_exams.ma103.midterm.y2020_unknown.p8
