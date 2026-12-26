module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p5

open scoped Matrix

@[expose] public section

/-- 线性变换 `T(x₁, x₂, x₃) = (2x₂, -x₁)`（`Fin` 下标从 0 起）。 -/
def T (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![2 * x 1, -x 0]

/-- 有序基 `E = {u₁, u₂, u₃}` 的基矩阵（各列依次为 `u₁, u₂, u₃`）。 -/
def eMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, -1;
     0, 2, 1;
     -1, 1, 1]

/-- 有序基 `F = {v₁, v₂}` 的基矩阵（各列依次为 `v₁, v₂`）。 -/
def fMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2;
     -1, -1]

/-- 所求表示矩阵 `[T]_E^F`：`matA` 的第 `j` 列是 `T(uⱼ)` 在基 `F` 下的坐标。 -/
def matA : Matrix (Fin 2) (Fin 3) ℝ :=
  !![2, -2, -4;
     -1, 3, 3]

end

end awesome_exams.ma103.midterm.y2020_unknown.p5
