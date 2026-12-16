module

public import awesome_exams.ma107.final.y2020_fall.p3.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p3

@[expose] public section

/-!
# 2020 秋 高等代数 I 期末 第 3 题

设 `M` 为域 `K` 上的线性空间，`M₁, M₂` 为 `M` 的子空间。本文件形式化第 3 题的三问：
交与和仍是子空间；由交空间的一组基扩充得到 `M₁`、`M₂` 的基后，合并向量组是 `M₁ + M₂`
的一组基；以及相应的维数公式。
-/

/-- 第 3-1 题：子空间的交与和仍是子空间。 -/
abbrev p3_1_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M1 M2 : Submodule K V),
    IsSubspace (K := K) (V := V) ((M1 : Set V) ∩ (M2 : Set V)) ∧
      IsSubspace (K := K) (V := V) (setSum (M1 : Set V) (M2 : Set V))

/-- 第 3-2 题：设 `α` 是 `M₁ ∩ M₂` 的一组基，`α, β` 是 `M₁` 的一组基，`α, γ` 是 `M₂`
的一组基，则 `α, β, γ` 是 `M₁ + M₂` 的一组基。 -/
abbrev p3_2_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M1 M2 : Submodule K V) (r s t : ℕ)
    (α : Fin r → V) (β : Fin s → V) (γ : Fin t → V),
    LinearIndependent K α →
    Submodule.span K (Set.range α) = M1 ⊓ M2 →
    LinearIndependent K (Sum.elim α β) →
    Submodule.span K (Set.range (Sum.elim α β)) = M1 →
    LinearIndependent K (Sum.elim α γ) →
    Submodule.span K (Set.range (Sum.elim α γ)) = M2 →
    LinearIndependent K (Sum.elim α (Sum.elim β γ)) ∧
      Submodule.span K (Set.range (Sum.elim α (Sum.elim β γ))) = M1 + M2

/-- 第 3-3 题：对有限维子空间 `M₁, M₂`，有
`dim M₁ + dim M₂ - dim (M₁ ∩ M₂) = dim (M₁ + M₂)`。 -/
abbrev p3_3_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M1 M2 : Submodule K V),
    FiniteDimensional K M1 →
    FiniteDimensional K M2 →
    Module.finrank K M1 + Module.finrank K M2 - Module.finrank K ↥(M1 ⊓ M2) =
      Module.finrank K ↥(M1 + M2)

end

end awesome_exams.ma107.final.y2020_fall.p3
