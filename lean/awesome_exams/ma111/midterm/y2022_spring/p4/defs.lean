module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p4

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 4 题：定义

题面：证明任意 `n` 阶复数域上的可逆矩阵 `A` 都存在平方根，也即存在 `n` 阶矩阵 `B`
使得 `A = B ^ 2`。

本文件抽取题面中的基本概念（`n` 为自然数，矩阵为 `Fin n → Fin n → ℂ` 的复方阵）：
- `IsInvertible A`：复方阵 `A` 可逆；在域 `ℂ` 上等价于行列式非零 `A.det ≠ 0`；
- `HasSquareRoot A`：复方阵 `A` 有平方根，即存在同阶复方阵 `B` 使 `B ^ 2 = A`
  （矩阵乘法下 `B` 的平方等于 `A`）。
-/

/-- 复 `n × n` 方阵 `A` 可逆。这里用行列式非零 `A.det ≠ 0` 刻画；在域 `ℂ` 上
这与“存在同阶矩阵 `A'` 使 `A * A' = 1` 且 `A' * A = 1`”（即 `IsUnit A`）等价。 -/
def IsInvertible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.det ≠ 0

/-- 复 `n × n` 方阵 `A` 有平方根：存在同阶复方阵 `B : Matrix (Fin n) (Fin n) ℂ`
使得 `B ^ 2 = A`，即矩阵乘法下 `B * B = A`。 -/
def HasSquareRoot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℂ, B ^ 2 = A

end

end awesome_exams.ma111.midterm.y2022_spring.p4
