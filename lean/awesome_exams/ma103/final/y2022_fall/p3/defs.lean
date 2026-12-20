module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p3

open scoped Matrix

@[expose] public section

/-- 第 3 题的 `n × n` 三对角矩阵 `A_n`：主对角线为 `1`，相邻副对角线为 `-a`，
其余元素为 `0`（`n = 0` 时为空矩阵）。 -/
def An (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then 1
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -a
    else 0

/-- 第 3 题中 `A_n` 的行列式 `D_n = det(A_n)`。 -/
def detAn (n : ℕ) (a : ℝ) : ℝ :=
  Matrix.det (An n a)

/-- `(b, c)` 是行列式序列 `D_n` 的递推常数：对一切 `n ≥ 3` 有
`D_n = b D_{n-1} + c D_{n-2}`。 -/
def IsRecurrenceConstants (a b c : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → detAn n a = b * detAn (n - 1) a + c * detAn (n - 2) a

/-- 状态向量 `x_n = (D_n, D_{n-1})ᵀ`。 -/
def xvec (n : ℕ) (a : ℝ) : Fin 2 → ℝ :=
  ![detAn n a, detAn (n - 1) a]

/-- `2 × 2` 实矩阵 `B` 是序列 `x_n` 的转移矩阵：对一切 `n ≥ 3` 有
`B *ᵥ x_{n-1} = x_n`。 -/
def IsTransitionMatrix (a : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → B *ᵥ xvec (n - 1) a = xvec n a

/-- 候选转移矩阵 `B = [[1, -a²], [1, 0]]`。 -/
def transitionMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -a ^ 2; 1, 0]

end

end awesome_exams.ma103.final.y2022_fall.p3
