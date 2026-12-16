module

public import awesome_exams.ma107.final.y2020_fall.p8_1.defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p8_1

open scoped Matrix

@[expose] public section

/-!
# 2020 秋 高等代数 I 期末 第 8-1 题

设 `V = ℂ^n`（`n ≥ 1`，即 `[NeZero n]`），`S, T` 是 `V` 上的线性变换，`S * T = T * S`，
`λ ∈ ℂ`。

- `p8_1_1_stmt`：`ker (S - λI)` 与 `range (S - λI)` 都是 `S`、`T` 的不变子空间；
- `p8_1_2_stmt`：`S, T` 有公共的特征向量；
- `p8_1_3_stmt`：存在 `ℂ^n` 的一组基，使 `S, T` 在这组基下的矩阵都是上三角矩阵。
-/

/-- 第 8-1 (1) 题：`ker (S - λI)` 与 `range (S - λI)` 都是 `S`、`T` 的不变子空间。 -/
abbrev p8_1_1_stmt : Prop :=
  ∀ {n : ℕ} [NeZero n] (S T : Module.End ℂ (Fin n → ℂ)) (lam : ℂ), S * T = T * S →
    IsInvariant S (LinearMap.ker (S - lam • 1)) ∧
      IsInvariant T (LinearMap.ker (S - lam • 1)) ∧
      IsInvariant S (LinearMap.range (S - lam • 1)) ∧
      IsInvariant T (LinearMap.range (S - lam • 1))

/-- 第 8-1 (2) 题：`S, T` 有公共的特征向量。 -/
abbrev p8_1_2_stmt : Prop :=
  ∀ {n : ℕ} [NeZero n] (S T : Module.End ℂ (Fin n → ℂ)), S * T = T * S →
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∃ μ ν : ℂ, S v = μ • v ∧ T v = ν • v

/-- 第 8-1 (3) 题：存在 `ℂ^n` 的一组基，使 `S, T` 在这组基下的矩阵都是上三角矩阵。 -/
abbrev p8_1_3_stmt : Prop :=
  ∀ {n : ℕ} [NeZero n] (S T : Module.End ℂ (Fin n → ℂ)), S * T = T * S →
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      (LinearMap.toMatrix b b S).IsUpperTriangular ∧
        (LinearMap.toMatrix b b T).IsUpperTriangular

end

end awesome_exams.ma107.final.y2020_fall.p8_1
