module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_b

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-B 题：定义

本题考察 `n` 阶方阵 `A = (a_{ij}) ∈ M_n(K)` 的最小多项式，其中对角元为 `0`、
非对角元为 `1`，即 `A = J - I`（`J` 为全 `1` 矩阵）。
-/

/-- 题面给定的 `n × n` 矩阵 `A = (a_{ij})`：对角元 `a_{ii} = 0`，非对角元
`a_{ij} = 1`（`i ≠ j`）。即 `A = J - I`，其中 `J` 为全 `1` 矩阵。 -/
def matrixA (n : ℕ) (K : Type*) [Field K] : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else 1

end

end awesome_exams.ma111.midterm.y2022_spring.p2_b
