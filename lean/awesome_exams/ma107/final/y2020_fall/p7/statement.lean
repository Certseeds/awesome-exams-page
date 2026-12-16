module

public import awesome_exams.ma107.final.y2020_fall.p7.defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p7

open scoped Matrix

@[expose] public section

/-!
# 2020 秋 高等代数 I 期末 第 7 题

设 `K` 是特征不为 `2` 的域，`A` 是 `K` 上的 `n` 阶方阵，`X` 是 `K^n` 中的列向量。

题面未指明数域；`7-1` 的（⇒）方向（由 `Aᵀ = -A` 推 `∀ X, XᵀAX = 0`）、`7-2`、`7-3` 都要用到 `2 ≠ 0`（特征为 `2` 时有反例），
故这里统一在特征不为 `2` 的域 `K` 上叙述。`XᵀAX` 用 `X ⬝ᵥ (A *ᵥ X)` 表示。
-/

/-- 第 7-1 题：`A` 反对称当且仅当对任意列向量 `X` 有 `XᵀAX = 0`。 -/
abbrev p7_1_stmt : Prop :=
  ∀ {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    IsSkewSymm A ↔ ∀ X : Fin n → K, X ⬝ᵥ (A *ᵥ X) = 0

/-- 第 7-2 题：`A` 对称且对任意 `X` 有 `XᵀAX = 0`，则 `A = 0`。 -/
abbrev p7_2_stmt : Prop :=
  ∀ {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    Matrix.IsSymm A → (∀ X : Fin n → K, X ⬝ᵥ (A *ᵥ X) = 0) → A = 0

/-- 第 7-3 题：任意方阵 `A` 可分解为对称阵 `B` 与反对称阵 `C` 之和。 -/
abbrev p7_3_stmt : Prop :=
  ∀ {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    ∃ B C : Matrix (Fin n) (Fin n) K, Matrix.IsSymm B ∧ IsSkewSymm C ∧ B + C = A

end

end awesome_exams.ma107.final.y2020_fall.p7
