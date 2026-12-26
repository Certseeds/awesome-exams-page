module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_2

open scoped Matrix

@[expose] public section

/-!
# 2020 线性代数 期中 选择题 1-(2)

题面：设 `A` 为 `m × n` 矩阵，`B` 为 `n × m` 矩阵，`I` 为 `m × m` 单位矩阵。
若 `A B = I`，则哪一项成立？

正确选项为 (C)：`A` 的行向量线性无关，且 `B` 的列向量线性无关。
数学理由：`m = rank(A B) ≤ rank(A) ≤ m` 得 `rank(A) = m`，而 `A` 有 `m` 个行向量，
故这 `m` 个行向量线性无关；同理 `rank(B) = m`，`B` 的 `m` 个列向量线性无关。

在 `A : Matrix (Fin m) (Fin n) ℝ` 中，`A i` 即第 `i` 个行向量（`Fin n → ℝ`）；
`B` 的列向量族写为 `fun j : Fin m => fun i : Fin n => B i j`（`Fin m` 索引，`Fin n → ℝ`）。

其余选项不必然成立：取 `m = 1, n = 2, A = !![1, 0], B = !![1; 0]`，则 `A * B = 1`，
但 `A` 的两个列向量 `(1)`、`(0)` 线性相关（否定 A 的前半），`B` 的两个行向量
`(1)`、`(0)` 线性相关（否定 B 的前半），`B` 的两个行向量也线性相关（否定 D 的后半）。
-/

/-- 1-(2) 题（正确选项 C）：若 `m × n` 实矩阵 `A` 与 `n × m` 实矩阵 `B` 满足 `A * B = 1`，
则 `A` 的行向量族与 `B` 的列向量族均线性无关。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
    A * B = 1 →
      LinearIndependent ℝ (fun i : Fin m => A i) ∧
        LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => B i j)

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_2
