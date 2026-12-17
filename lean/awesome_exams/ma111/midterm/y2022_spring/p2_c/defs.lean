module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_c

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-C 题：定义

本题考察实二次型
`q(x₁, …, xₙ) = n * (∑ i, xᵢ ^ 2) - (∑ i, xᵢ) ^ 2` 的秩（也即其 Gram 矩阵的秩）。
本文件抽取题面中的两个对象：
- `quadForm n`：上述二次型 `q : (Fin n → ℝ) → ℝ`；
- `gram n`：`q` 的 Gram 矩阵 `G = n I - J`，其中 `J` 为全 `1` 矩阵，
  故对角元为 `n - 1`、非对角元为 `-1`，满足 `q(x) = xᵀ G x`。
-/

/-- 第 2-C 题给定的 `n` 元实二次型 `q(x₁, …, xₙ) = n * (∑ i, (xᵢ) ^ 2) - (∑ i, xᵢ) ^ 2`，
即对 `x : Fin n → ℝ` 返回 `(n : ℝ) * ∑ i, (x i) ^ 2 - (∑ i, x i) ^ 2`。 -/
def quadForm (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2

/-- 第 2-C 题二次型 `quadForm n` 的 Gram 矩阵 `G = n I - J`（`J` 为全 `1` 矩阵）：
对角元为 `n - 1`、非对角元为 `-1`，满足 `quadForm n x = xᵀ G x`（其中
`x` 视为列向量）。 -/
def gram (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (n : ℝ) - 1 else -1

end

end awesome_exams.ma111.midterm.y2022_spring.p2_c
