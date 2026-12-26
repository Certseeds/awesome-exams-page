module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p7

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第七大题 定义

7-(A)：`rotA` 为绕原点逆时针旋转 `60°`（即 `π/3`）的旋转矩阵。
由于 `cos 60° = 1/2`、`sin 60° = √3/2`，其标准矩阵为
`!![1/2, -√3/2; √3/2, 1/2]`。

7-(B) 原题 OCR 核对说明：Markdown 原文第 175 行印作 `the ez plane`，
三个坐标平面（`xy`、`yz`、`zx`）互异，且线性变换将不同坐标平面映到
不同的像平面 `Π₁, Π₂, Π₃`，故中间被 OCR 误作 `e` 的字母应为 `y`（手写 `y`），
即中间平面为 `yz` 平面（`p 0 = 0`）。首尾分别为 `xy` 平面（`p 2 = 0`）
与 `zx` 平面（`p 1 = 0`）。

矩阵 `matM` 的三列分别取三条交线方向向量：
- 第 0 列 `c₀ = (-3, 0, 3)` = `n₁ × n₃` 方向，属于 `Π₁ ∩ Π₃`；
- 第 1 列 `c₁ = (5, -2, -3)` = `n₁ × n₂` 方向，属于 `Π₁ ∩ Π₂`；
- 第 2 列 `c₂ = (-7, -2, 3)` = `n₂ × n₃` 方向，属于 `Π₂ ∩ Π₃`。
其中 `n₁ = (1, 1, 1)`、`n₂ = (2, -1, 4)`、`n₃ = (-1, 2, -1)` 为三个平面法向量。

SymPy 精确核验结果：
- `matM = !![-3, 5, -7; 0, -2, -2; 3, -3, 3]`，`det(matM) = -36 ≠ 0`；
- `xy` 平面像为 `Π₁`：对 `p ∈ Π₁`，原像见证
  `x = ![-p 0 / 3 - 5 * p 1 / 6, -p 1 / 2, 0]`；
- `yz` 平面像为 `Π₂`：对 `p ∈ Π₂`（`p 2 = -p 0 / 2 + p 1 / 4`），原像见证
  `x = ![0, p 0 / 12 - 7 * p 1 / 24, -p 0 / 12 - 5 * p 1 / 24]`；
- `zx` 平面像为 `Π₃`：对 `p ∈ Π₃`（`p 2 = -p 0 + 2 * p 1`），原像见证
  `x = ![-p 0 / 3 + 7 * p 1 / 6, 0, -p 1 / 2]`。
-/

/-- 7-(A) 中逆时针旋转 `60°` 的 `2 × 2` 旋转矩阵。 -/
noncomputable def rotA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, -(Real.sqrt 3 / 2);
     Real.sqrt 3 / 2, 1 / 2]

/-- 7-(B) 中满足三个坐标平面到 `Π₁, Π₂, Π₃` 映射的矩阵代表（标准基下）。 -/
def matM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3, 5, -7;
     0, -2, -2;
     3, -3, 3]

end

end awesome_exams.ma103.midterm.y2020_unknown.p7
