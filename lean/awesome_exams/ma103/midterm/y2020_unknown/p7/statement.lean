module

public import awesome_exams.ma103.midterm.y2020_unknown.p7.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p7

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第七大题命题

7-(A)：求使 `R² → R², v ↦ A v` 将每个向量逆时针旋转 `60°` 的矩阵 `A` 及 `A^2020`。
`p7_1_stmt` 第一合取给出 `rotA` 的 60° 旋转坐标公式（`cos 60° = 1/2`、
`sin 60° = √3/2`，故旋转公式为 `(x, y) ↦ (x/2 - y√3/2, x√3/2 + y/2)`），
第二合取给出 `rotA ^ 2020 = rotA ^ 4 = -rotA` 的显式值。

7-(B)：求标准基下把 `xy` 平面映到 `Π₁`、把 `yz` 平面映到 `Π₂`、
把 `zx` 平面映到 `Π₃` 的线性变换的矩阵代表。
（原题 `ez` 为 `yz` 的 OCR 误识，详见 `defs.lean` 注释。）
-/

/-- 7-(A) 命题：`rotA` 为 60° 逆时针旋转矩阵，且 `rotA ^ 2020` 等于 240° 旋转矩阵。 -/
abbrev p7_1_stmt : Prop :=
  (∀ x y : ℝ, rotA *ᵥ ![x, y] = ![x / 2 - y * Real.sqrt 3 / 2, x * Real.sqrt 3 / 2 + y / 2]) ∧
    rotA ^ 2020 = !![-1 / 2, Real.sqrt 3 / 2; -(Real.sqrt 3 / 2), -1 / 2]

/-- 7-(B) 命题：`matM` 可逆，且其线性变换把 `xy, yz, zx` 平面分别映到 `Π₁, Π₂, Π₃`。 -/
abbrev p7_2_stmt : Prop :=
  Matrix.det matM ≠ 0 ∧
    {y : Fin 3 → ℝ | ∃ x : Fin 3 → ℝ, x 2 = 0 ∧ matM *ᵥ x = y} =
      {p : Fin 3 → ℝ | p 0 + p 1 + p 2 = 0} ∧
    {y : Fin 3 → ℝ | ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ matM *ᵥ x = y} =
      {p : Fin 3 → ℝ | 2 * p 0 - p 1 + 4 * p 2 = 0} ∧
    {y : Fin 3 → ℝ | ∃ x : Fin 3 → ℝ, x 1 = 0 ∧ matM *ᵥ x = y} =
      {p : Fin 3 → ℝ | -p 0 + 2 * p 1 - p 2 = 0}

/-- 第七大题总命题：7-(A) 与 7-(B) 的合取。 -/
abbrev p7_stmt : Prop := p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma103.midterm.y2020_unknown.p7
