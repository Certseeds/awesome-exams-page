module

public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_2

@[expose] public section

/-- `A` 是幂零矩阵：存在正整数 `k`，使得 `A ^ k = 0`。

按通常约定，幂零矩阵只针对方阵定义；零矩阵也是幂零矩阵（取 `k = 1`），
此处不额外要求 `A ≠ 0`。 -/
def IsNilpotentMatrix {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : Prop :=
  ∃ k : ℕ, 0 < k ∧ A ^ k = 0

/-- 第 1 题 (1-2) 答案中的第一个矩阵
$A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$，对任意域 `K` 定义。 -/
def matA {K : Type*} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

/-- 第 1 题 (1-2) 答案中的第二个矩阵
$B = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$，对任意域 `K` 定义。 -/
def matB {K : Type*} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 0; 1, 0]

end

end awesome_exams.ma111.midterm.y2020_spring.p1_2
