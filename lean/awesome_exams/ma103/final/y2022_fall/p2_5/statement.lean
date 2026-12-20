module

public import awesome_exams.ma103.final.y2022_fall.p2_5.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_5

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-5

设 `A` 为 `4 × 4` 实对称矩阵，满足 `A² + A = 0` 且 `rank A = 3`。
由 `A² + A = 0`，特征值只可能是 `0` 或 `-1`；实对称矩阵可正交对角化，
且 `rank A = 3` 意味着特征值 `0` 的几何重数为 `1`、`-1` 的重数为 `3`。
故与 `A` 相似的对角矩阵（不计对角元次序）为 `diag(-1, -1, -1, 0)`。
-/

/-- 2-5 题：对任意满足 `Aᵀ = A`、`A² + A = 0` 且 `rank A = 3` 的
`4 × 4` 实矩阵 `A`，`A` 与对角矩阵 `diag(-1, -1, -1, 0)` 相似。 -/
abbrev p2_5_stmt : Prop :=
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
    Aᵀ = A →
    A ^ 2 + A = 0 →
    Matrix.rank A = 3 →
    IsSimilar4 A diagAns

end

end awesome_exams.ma103.final.y2022_fall.p2_5
