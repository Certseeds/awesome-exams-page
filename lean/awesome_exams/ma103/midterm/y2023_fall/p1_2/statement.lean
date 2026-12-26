module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_2

@[expose] public section

/-!
# MA103 2023 秋期中 选择题 1-2

题面：下列关于矩阵列向量组与行向量组的命题哪项正确？

正确选项为 (B)：任意 `5×7` 实矩阵的列向量组均线性相关，
因为 `ℝ⁵` 中任意 `7` 个向量必然线性相关（`7 > 5`）。

其余选项错误的原因（记录在注释中，不写入命题）：
- (A) 列向量组线性无关的非方阵不保证对任意 `b` 方程 `Ax = b` 都有解，
  例如 `2×1` 矩阵 `[1; 0]` 列向量无关，但 `b = (0, 1)ᵀ` 时无解；
- (C) 列向量组相关不蕴含行向量组相关，例如 `1×2` 矩阵 `[1, 0]`
  的列向量组相关，但唯一的行向量 `(1, 0)` 非零、线性无关；
- (D) 行空间与列空间的维数都等于矩阵的秩 `rank`，二者维数必然相等。
-/

/-- 1-2 题（正确选项 B）：任意 `5×7` 实矩阵的列向量组均线性相关。 -/
abbrev p1_2_stmt : Prop :=
  ∀ A : Matrix (Fin 5) (Fin 7) ℝ,
    ¬ LinearIndependent ℝ (fun j : Fin 7 => fun i : Fin 5 => A i j)

end

end awesome_exams.ma103.midterm.y2023_fall.p1_2
