module

public import awesome_exams.ma103.final.y2022_fall.p6.defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p6

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 第六题

对任意 `a = (a₁, …, aₙ)ᵀ ∈ ℝⁿ`，令 `‖a‖ = sqrt(a₁² + ⋯ + aₙ²)`。
设 `x, y ∈ ℝⁿ` 为非零向量。各小问形式化为：

- (A) 若存在正交矩阵 `S` 使 `S x = y`，则 `‖x‖ = ‖y‖`。
- (B) `N(xᵀ)` 的维数为 `n - 1`。
- (C) 若 `α₂, …, αₙ` 是 `N(xᵀ)` 的一组基，则 `α₁ := x, α₂, …, αₙ` 线性无关。
- (D) 以 `α₁, …, αₙ` 为列构成矩阵 `A`，若 `A = Q R` 且 `Q` 正交、`R` 上三角，
  则 `|r₁₁| = ‖x‖`（`r₁₁ = R 0 0`）。
- (E) 若 `‖x‖ = ‖y‖`，则存在正交矩阵 `S` 使 `S x = y`。

题面末尾小问编号写作 `(e)`（小写），按上下文为小问 `(E)` 的笔误，
此处命名为 `p6_e_stmt`。
-/

/-- 6(A) 题：若正交矩阵 `S` 将 `x` 映到 `y`，则 `‖x‖ = ‖y‖`。 -/
abbrev p6_a_stmt : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    x ≠ 0 →
    y ≠ 0 →
    (∃ S : Matrix (Fin n) (Fin n) ℝ, IsOrthogonal S ∧ S *ᵥ x = y) →
    vecNorm x = vecNorm y

/-- 6(B) 题：对非零 `x ∈ ℝⁿ`，`xᵀ` 的零空间 `N(xᵀ)` 的维数为 `n - 1`。 -/
abbrev p6_b_stmt : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    x ≠ 0 →
    Module.finrank ℝ (nullSpace x) = n - 1

/-- 6(C) 题：若 `α₂, …, αₙ` 是 `N(xᵀ)` 的一组基，则把 `x` 前置于它们得到的
`α₁ := x, α₂, …, αₙ` 线性无关。 -/
abbrev p6_c_stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ),
    x ≠ 0 →
    ∀ α : Fin (n - 1) → (Fin n → ℝ),
      IsBasisOfNullspace x α →
      LinearIndependent ℝ (augFamily n hn x α)

/-- 6(D) 题：若以 `α₁ := x, α₂, …, αₙ` 为列构成矩阵 `A`，且有 QR 分解
`A = Q R`（`Q` 正交、`R` 上三角），则 `|r₁₁| = ‖x‖`。 -/
abbrev p6_d_stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ),
    x ≠ 0 →
    ∀ α : Fin (n - 1) → (Fin n → ℝ),
      IsBasisOfNullspace x α →
      ∀ Q R : Matrix (Fin n) (Fin n) ℝ,
        IsOrthogonal Q →
        IsUpperTriangular R →
        colMatrix (augFamily n hn x α) = Q * R →
        |R ⟨0, hn⟩ ⟨0, hn⟩| = vecNorm x

/-- 6(E) 题：若非零向量 `x, y` 满足 `‖x‖ = ‖y‖`，则存在正交矩阵 `S` 使 `S x = y`。 -/
abbrev p6_e_stmt : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    x ≠ 0 →
    y ≠ 0 →
    vecNorm x = vecNorm y →
    ∃ S : Matrix (Fin n) (Fin n) ℝ, IsOrthogonal S ∧ S *ᵥ x = y

/-- 第六题整体命题：(A)、(B)、(C)、(D)、(E) 五小问的合取。 -/
abbrev p6_stmt : Prop :=
  p6_a_stmt ∧ p6_b_stmt ∧ p6_c_stmt ∧ p6_d_stmt ∧ p6_e_stmt

end

end awesome_exams.ma103.final.y2022_fall.p6
