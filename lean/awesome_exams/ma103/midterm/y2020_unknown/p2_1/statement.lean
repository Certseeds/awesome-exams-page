module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第二大题 (I)（原题编号为大写字母 I）

设 `A, B` 为可逆 `n × n` 实矩阵，求分块矩阵 `[[0, A], [B, 0]]` 的逆矩阵。

`Matrix.fromBlocks A11 A12 A21 A22` 的四个参数依次为左上、右上、左下、右下块，
故左上零块、右上 `A`、左下 `B`、右下零块写作 `Matrix.fromBlocks 0 A B 0`。
其逆矩阵为 `[[0, B⁻¹], [A⁻¹, 0]]`，即右上放 `B⁻¹`、左下放 `A⁻¹`。
-/

/-- 第二大题 (I)：可逆矩阵 `A, B` 构成的反对角分块矩阵之逆为 `[[0, B⁻¹], [A⁻¹, 0]]`。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.det ≠ 0 → B.det ≠ 0 →
      (Matrix.fromBlocks 0 A B 0)⁻¹ = Matrix.fromBlocks 0 B⁻¹ A⁻¹ 0

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_1
