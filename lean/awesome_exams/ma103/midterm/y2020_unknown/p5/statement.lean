module

public import awesome_exams.ma103.midterm.y2020_unknown.p5.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第五大题（线性变换在有序基下的表示矩阵）

`E`、`F` 分别为 `ℝ³`、`ℝ²` 的有序基，求表示矩阵 `[T]_E^F` 即 `matA`。
定义恒等式：对任意 `E` 坐标向量 `x`，`fMat *ᵥ (matA *ᵥ x) = T (eMat *ᵥ x)`，
即 `[T v]_F = [T]_E^F [v]_E` 的标准坐标展开。
-/

/-- 子命题 1：基矩阵 `eMat` 可逆（列向量构成 `ℝ³` 的基）。 -/
abbrev p5_1_stmt : Prop := eMat.det ≠ 0

/-- 子命题 2：基矩阵 `fMat` 可逆（列向量构成 `ℝ²` 的基）。 -/
abbrev p5_2_stmt : Prop := fMat.det ≠ 0

/-- 子命题 3：`matA` 满足坐标恒等式 `F [T v]_F = T (E [v]_E)`。 -/
abbrev p5_3_stmt : Prop :=
  ∀ x : Fin 3 → ℝ, fMat *ᵥ (matA *ᵥ x) = T (eMat *ᵥ x)

/-- 第五大题命题：`matA` 是 `T` 在基 `E`、`F` 下的表示矩阵。 -/
abbrev p5_stmt : Prop := p5_1_stmt ∧ p5_2_stmt ∧ p5_3_stmt

end

end awesome_exams.ma103.midterm.y2020_unknown.p5
