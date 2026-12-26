module

public import awesome_exams.ma103.midterm.y2024_fall.p4.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p4

@[expose] public section

/-!
# MA103 2024 秋期中 第四大题

给定 `4×4` 实矩阵 `A` 与向量 `b = (3, 3, 3, 9)ᵀ`：

- (a) 求 `A` 的简化行阶梯形 `R`（用可逆矩阵 `P` 使 `P * A = R` 刻画）；
- (b) 分别求行空间 `C(Aᵀ)`、列空间 `C(A)`、左零空间 `N(Aᵀ)` 的一组基；
- (c) 求方程组 `A * x = b` 的全部解。
-/

/-- (a) `matR` 为 `matA` 的简化行阶梯形：`matP` 可逆，
`matP * matA = matR`，且 `matR` 主元在第 1、2、4 列、末行全 0。 -/
abbrev p4_a_stmt : Prop :=
  matP.det ≠ 0 ∧ matP * matA = matR ∧
    matR = !![1, 0, 2, 0; 0, 1, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- (b1) 行空间 `C(Aᵀ)` 的一组基：`R` 的三个非零行。 -/
abbrev p4_b1_stmt : Prop :=
  LinearIndependent ℝ
      (![![1, 0, 2, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]] : Fin 3 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![1, 0, 2, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]] : Fin 3 → (Fin 4 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA.transpose)

/-- (b2) 列空间 `C(A)` 的一组基：`A` 的第 1、2、4 列。 -/
abbrev p4_b2_stmt : Prop :=
  LinearIndependent ℝ
      (![![1, 1, 1, 3], ![0, 1, 0, 2], ![0, 0, 1, 0]] : Fin 3 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![1, 1, 1, 3], ![0, 1, 0, 2], ![0, 0, 1, 0]] : Fin 3 → (Fin 4 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA)

/-- (b3) 左零空间 `N(Aᵀ)` 的一组基：`(-1, -2, 0, 1)ᵀ`。 -/
abbrev p4_b3_stmt : Prop :=
  LinearIndependent ℝ (![![-1, -2, 0, 1]] : Fin 1 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ (Set.range (![![-1, -2, 0, 1]] : Fin 1 → (Fin 4 → ℝ))) =
      LinearMap.ker (Matrix.mulVecLin matA.transpose)

/-- (c) `A * x = b` 的完全解：特解 `(1, -1, 1, 0)ᵀ` 加 `k • (-2, -1, 1, 0)ᵀ`。 -/
abbrev p4_c_stmt : Prop :=
  ∀ vecX : Fin 4 → ℝ, matA.mulVec vecX = vecB ↔
    ∃ k : ℝ, vecX = ![1, -1, 1, 0] + k • ![-2, -1, 1, 0]

end

end awesome_exams.ma103.midterm.y2024_fall.p4
