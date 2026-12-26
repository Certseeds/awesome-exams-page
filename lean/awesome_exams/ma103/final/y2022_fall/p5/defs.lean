module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p5

open scoped Matrix

@[expose] public section

/-- 第 5 题二次型
`f(x₁, x₂, x₃) = x₁² + 2 x₂² - 2 x₃² - 4 x₁ x₃`。 -/
def quadForm (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 + 2 * x 1 ^ 2 - 2 * x 2 ^ 2 - 4 * x 0 * x 2

/-- 与上述二次型对应的对称矩阵
`A = [[1, 0, -2], [0, 2, 0], [-2, 0, -2]]`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -2; 0, 2, 0; -2, 0, -2]

/-- 一个将 `A` 正交对角化的正交矩阵 `Q`（列分别为特征值 `2, 2, -3` 的
标准正交特征向量）。 -/
noncomputable def Q0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ -2 / Real.sqrt 5, 0, 1 / Real.sqrt 5;
      0, 1, 0;
      1 / Real.sqrt 5, 0, 2 / Real.sqrt 5]

/-- 实方阵 `Q` 正交：`Qᵀ * Q = 1`。 -/
def IsOrthogonal3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- 由对称矩阵 `A` 与常数 `c` 定义的二次曲面 `xᵀ A x = c` 是单叶双曲面的标准形：
存在正交坐标变换 `Q` 及 `a, b, d > 0`，使
`Qᵀ A Q = diagonal (c/a², c/b², -c/d²)`，即在新坐标 `y = Qᵀ x` 下方程为
`y₁²/a² + y₂²/b² - y₃²/d² = 1`（当 `c > 0`）。 -/
def IsHyperboloidOneSheet (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b d : ℝ),
    IsOrthogonal3 Q ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
      Qᵀ * A * Q =
        Matrix.diagonal ![c / a ^ 2, c / b ^ 2, -(c / d ^ 2)]

/-- 二次曲面 `xᵀ A x = c` 是双叶双曲面的标准形：正交变换后对角元一正两负。 -/
def IsHyperboloidTwoSheets (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b d : ℝ),
    IsOrthogonal3 Q ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
      Qᵀ * A * Q =
        Matrix.diagonal ![c / a ^ 2, -(c / b ^ 2), -(c / d ^ 2)]

/-- 二次曲面 `xᵀ A x = c` 是椭球面的标准形：正交变换后对角元三正。 -/
def IsEllipsoid (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b d : ℝ),
    IsOrthogonal3 Q ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
      Qᵀ * A * Q =
        Matrix.diagonal ![c / a ^ 2, c / b ^ 2, c / d ^ 2]

end

end awesome_exams.ma103.final.y2022_fall.p5
