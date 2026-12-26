module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p6

@[expose] public section

/-!
# 第六大题（秩 1 矩阵与分块矩阵的秩）公共定义

`A = u vᵀ` 即 `Matrix.vecMulVec u v`。
分块矩阵 `M = [[uᵀ v, 0], [0, v uᵀ]]` 的指标类型为 `Fin 1 ⊕ Fin n`，
左上角 `1 × 1` 块为 `uᵀ v = ∑ i, u i * v i`，
右下角 `n × n` 块为 `Matrix.vecMulVec v u`。
-/

/-- 分块矩阵 `M = [[uᵀ v, 0], [0, v uᵀ]]`。 -/
noncomputable def blockMat {n : ℕ} (u v : Fin n → ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 => ∑ i : Fin n, u i * v i) 0 0 (Matrix.vecMulVec v u)

end

end awesome_exams.ma103.midterm.y2022_fall.p6
