module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p4

open scoped Matrix

@[expose] public section

/-- 第四大题给定的 `3 × 5` 实矩阵 `A`。 -/
def matA : Matrix (Fin 3) (Fin 5) ℝ :=
  !![0, 1, 2, 3, 4;
     0, 1, 2, 4, 6;
     0, 0, 0, 1, 2]

/-- 列空间 `C(A)` 的基：主元列（下标 `1`、`3`）。 -/
def colBasis : Fin 2 → (Fin 3 → ℝ) :=
  ![![1, 1, 0], ![3, 4, 1]]

/-- 零空间 `N(A)` 的基（经 SymPy 精确核验）。 -/
def nullBasis : Fin 3 → (Fin 5 → ℝ) :=
  ![![1, 0, 0, 0, 0], ![0, -2, 1, 0, 0], ![0, 2, 0, -2, 1]]

/-- 行空间 `C(Aᵀ)` 的基：取第 0、2 行，第 1 行为二者之和。 -/
def rowBasis : Fin 2 → (Fin 5 → ℝ) :=
  ![![0, 1, 2, 3, 4], ![0, 0, 0, 1, 2]]

/-- 左零空间 `N(Aᵀ)` 的基：满足 `row0 - row1 + row2 = 0`。 -/
def leftNullBasis : Fin 1 → (Fin 3 → ℝ) :=
  ![![1, -1, 1]]

end

end awesome_exams.ma103.midterm.y2020_unknown.p4
