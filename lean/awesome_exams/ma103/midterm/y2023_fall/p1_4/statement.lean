module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_4

@[expose] public section

/-!
# MA103 2023 秋期中 选择题 1-4

题面：下列关于矩阵幂、对称矩阵与线性方程组的命题哪项正确？

正确选项为 (B)：设 `A` 为 `d×d` 矩阵且秩为 `1`，则对任意正整数 `k`，
存在实常数 `c`（依赖于 `A` 与 `k`）使得 `A ^ k = c • A`。
理由：秩 `1` 方阵可写成列向量与行向量的外积 `A = u vᵀ`，
记标量 `s = ∑ i, u i * v i`，则 `A ^ 2 = s • A`，归纳得 `A ^ k = s ^ (k - 1) • A`；
当 `d = 0` 时 `rank A = 0 ≠ 1`，前提不成立，命题自动为真。

其余选项错误的原因（记录在注释中，不写入命题）：
- (A) 列向量组线性无关的非方阵不保证对任意 `b` 方程 `Ax = b` 都有解；
- (C) 两个对称矩阵的乘积不一定对称，例如 `A = !![0, 1; 1, 0]` 与
  `B = !![1, 0; 0, 2]` 均对称，但 `A * B = !![0, 2; 1, 0]` 不对称；
- (D) 满行秩只保证方程组有解，不保证解唯一（即零解不唯一），
  例如 `1×2` 矩阵 `[1, 0]` 满行秩，但齐次方程有非零解 `(0, 1)ᵀ`。
-/

/-- 1-4 题（正确选项 B）：秩为 `1` 的方阵，其正整数次幂均为自身的实数倍。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (d k : ℕ), 0 < k →
    ∀ (A : Matrix (Fin d) (Fin d) ℝ), Matrix.rank A = 1 → ∃ c : ℝ, A ^ k = c • A

end

end awesome_exams.ma103.midterm.y2023_fall.p1_4
