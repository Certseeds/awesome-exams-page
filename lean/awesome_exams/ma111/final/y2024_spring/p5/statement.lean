module

public import awesome_exams.ma111.final.y2024_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 5 题命题

本文件形式化第 5 题四小问（题面约定：`ℂ` 上的方阵；已知每个矩阵都可以上三角化）：

- `p5_1_stmt`（5-1）：每个 `n × n` 复矩阵都是酉可三角化的：存在酉矩阵 `U`
  使 `Uᴴ * A * U` 为上三角矩阵。
- `p5_2_stmt`（5-2）：对正规矩阵 `A`，属于不同特征值 `lam ≠ mu` 的特征向量
  `v`、`w`（即 `A *ᵥ v = lam • v`、`A *ᵥ w = mu • w`）互相正交，
  即 `star v ⬝ᵥ w = 0`（Hermite 内积为零）。
- `p5_3_stmt`（5-3）：每个正规矩阵 `A` 都是酉可对角化的：存在酉矩阵 `U` 与
  `d : Fin n → ℂ` 使 `Uᴴ * A * U = diagonal d`。
- `p5_4_stmt`（5-4）：`A` 酉可对角化当且仅当 `A` 是正规矩阵。

记号约定：`Aᴴ` 为共轭转置，`1` 为矩阵单位元，`A *ᵥ v` 为矩阵乘列向量，
`star v` 为逐分量共轭，`star v ⬝ᵥ w = ∑ i, conj (v i) * w i` 为 Hermite 内积；
`IsUnitary`、`IsNormal`、`IsUpperTriangular` 见 `defs.lean`。

说明：
- 5-2 中特征值变量名用 `lam`、`mu`：Lean 中 `λ` 是 lambda 保留字，不能用作绑定变量名；
  它们对应题面中的特征值 `λ`、`μ`。`v`、`w` 允许为零向量（特征空间按定义含零向量），
  此时结论 `star v ⬝ᵥ w = 0` 仍真；若 `v ≠ 0`、`w ≠ 0`，则这正是通常的属于不同特征值的
  特征向量正交。
- 5-2 中 `star v ⬝ᵥ w` 即 `ℂ` 上标准 Hermite 内积 `⟨v, w⟩ = ∑ i, conj (v i) * w i`，
  故 `star v ⬝ᵥ w = 0` 正是 `v` 与 `w` 正交。
- 各小问均以 `∀ (n : ℕ)` 开头；`n = 0` 时 `Matrix (Fin 0) (Fin 0) ℂ` 只有空矩阵，
  `Fin 0 → ℂ` 只有零向量，四问在退化情形下均为真（`IsUnitary`、酉可对角化等按空矩阵理解）。
- 5-4 的左件与 5-3 的结论形式一致（`∃ U, IsUnitary U ∧ ∃ d, Uᴴ * A * U = diagonal d`），
  右件为 `IsNormal A`。
-/

/-- 5-1：每个 `n × n` 复矩阵都是酉可三角化的：存在酉矩阵 `U` 使
`Uᴴ * A * U` 为上三角矩阵。 -/
abbrev p5_1_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnitary U ∧ IsUpperTriangular (Uᴴ * A * U)

/-- 5-2：正规矩阵 `A` 的属于不同特征值的特征向量互相正交：若
`A *ᵥ v = lam • v`、`A *ᵥ w = mu • w` 且 `lam ≠ mu`，则
`star v ⬝ᵥ w = 0`（Hermite 内积为零）。`v`、`w` 允许为零向量。 -/
abbrev p5_2_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsNormal A →
    ∀ (lam mu : ℂ), lam ≠ mu → ∀ v w : Fin n → ℂ,
      A *ᵥ v = lam • v → A *ᵥ w = mu • w → star v ⬝ᵥ w = 0

/-- 5-3：每个正规矩阵 `A` 都是酉可对角化的：存在酉矩阵 `U` 及对角元
`d : Fin n → ℂ` 使 `Uᴴ * A * U = diagonal d`。 -/
abbrev p5_3_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsNormal A →
    ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnitary U ∧
      ∃ d : Fin n → ℂ, Uᴴ * A * U = Matrix.diagonal d

/-- 5-4：矩阵 `A` 酉可对角化当且仅当 `A` 是正规矩阵。 -/
abbrev p5_4_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnitary U ∧
      ∃ d : Fin n → ℂ, Uᴴ * A * U = Matrix.diagonal d) ↔ IsNormal A

/-- 第 5 题总命题：`5-1` 至 `5-4` 四小问的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt ∧ p5_3_stmt ∧ p5_4_stmt

end

end awesome_exams.ma111.final.y2024_spring.p5
