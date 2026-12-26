module

public import awesome_exams.ma103.final.y2022_fall.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p5

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 第五题

考虑二次型 `f(x₁, x₂, x₃) = x₁² + 2 x₂² - 2 x₃² - 4 x₁ x₃`。

- (A) 对称矩阵为 `A = [[1, 0, -2], [0, 2, 0], [-2, 0, -2]]`，
  特征值为 `2, 2, -3`；`Q0` 的列是相应标准正交特征向量，
  `Q0ᵀ A Q0 = diag(2, 2, -3)`。
- (B) 曲面 `f(x, y, z) = 2023` 在正交变换下化为
  `2 u² + 2 v² - 3 w² = 2023`，即
  `u²/(2023/2) + v²/(2023/2) - w²/(2023/3) = 1`，
  是单叶双曲面，对应选项 (A)。
  该命题通过 `IsHyperboloidOneSheet matA 2023` 将“单叶双曲面”的数学标准形
  实质编码为：存在正交变换使二次型对角元为两正一负且符号化为
  `y₁²/a² + y₂²/b² - y₃²/d² = 1`。
-/

/-- 5(A) 题：`matA` 是唯一满足 `xᵀ A x = f(x)` 的对称矩阵；
`Q0` 是正交矩阵且 `Q0ᵀ matA Q0 = diag(2, 2, -3)`。 -/
abbrev p5_a_stmt : Prop :=
  matAᵀ = matA ∧
    (∀ x : Fin 3 → ℝ, quadForm x = dotProduct x (matA *ᵥ x)) ∧
    (∀ A' : Matrix (Fin 3) (Fin 3) ℝ, A'ᵀ = A' →
      (∀ x : Fin 3 → ℝ, quadForm x = dotProduct x (A' *ᵥ x)) → A' = matA) ∧
    IsOrthogonal3 Q0 ∧
    Q0ᵀ * matA * Q0 = Matrix.diagonal ![(2 : ℝ), 2, -3]

/-- 5(B) 题：曲面 `f(x, y, z) = 2023` 是单叶双曲面（选项 (A)），
且不是双叶双曲面（排除 (B)）或椭球面（排除 (C)）。 -/
abbrev p5_b_stmt : Prop :=
  IsHyperboloidOneSheet matA 2023 ∧
    ¬ IsHyperboloidTwoSheets matA 2023 ∧
    ¬ IsEllipsoid matA 2023

/-- 第五题整体命题：(A)、(B) 两小问的合取。 -/
abbrev p5_stmt : Prop :=
  p5_a_stmt ∧ p5_b_stmt

end

end awesome_exams.ma103.final.y2022_fall.p5
