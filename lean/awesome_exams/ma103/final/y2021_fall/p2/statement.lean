module

public import awesome_exams.ma103.final.y2021_fall.p2.defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p2

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 2 题

设 `T ∈ ℒ(ℝ³)` 由 `T(x₁,x₂,x₃) = (2x₁, x₂-x₃, x₂+x₃)` 定义；其矩阵为
`[[2,0,0],[0,1,-1],[0,1,1]]`，特征多项式（试卷约定 `det(tI - T)` 的相反数，即
`det(T - tI)`，这里采用通常的 `det(tI - T)` 计算特征值）为
`(t - 2)(t² - 2t + 2)`，特征值为 `2, 1+i, 1-i`。

数域说明：
- 2-a、2-b 在扩域 `ℂ` 上叙述，因为 `T ∈ ℒ(ℝ³)` 的复特征值 `1 ± i` 与复 Jordan 形
  只在 `ℂ` 上出现；在 `ℝ` 上 `T` 的特征值只有 `2`，且 `T` 不可对角化，其实 Jordan 形
  为实分块 `diag(2, [[1,-1],[1,1]])`。为避免实 Jordan 形约定歧义，2-b 采用 `ℂ` 上
  的（对角）Jordan 形与复 Jordan 基，具体矩阵与基向量均已给出。
- 2-c 的极小多项式在 `ℝ` 上仍为 `t³ - 4t² + 6t - 4`（与其在 `ℂ` 上相同）。
- 2-d、2-e 的迹与行列式不受扩域影响。
-/

/-- 第 2-a 题：`T` 在 `ℂ` 上的特征值恰为 `2, 1+i, 1-i`，对应的三个特征空间分别为
`span{(1,0,0)}`, `span{(0,1,-i)}`, `span{(0,1,i)}`。 -/
abbrev p2_a_stmt : Prop :=
  Module.End.eigenspace T2C 2 = Submodule.span ℂ ({eigVec2} : Set (Fin 3 → ℂ)) ∧
    Module.End.eigenspace T2C (1 + Complex.I) =
      Submodule.span ℂ ({eigVecPlus} : Set (Fin 3 → ℂ)) ∧
    Module.End.eigenspace T2C (1 - Complex.I) =
      Submodule.span ℂ ({eigVecMinus} : Set (Fin 3 → ℂ)) ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue T2C μ ↔
      μ = 2 ∨ μ = 1 + Complex.I ∨ μ = 1 - Complex.I

/-- 第 2-b 题：`T` 的复 Jordan 形为 `J = diag(2, 1+i, 1-i)`，Jordan 基矩阵 `P`
（列依次为 `(1,0,0), (0,1,-i), (0,1,i)`）可逆且满足 `A P = P J`。 -/
abbrev p2_b_stmt : Prop :=
  jordanBasisMatrix2.det ≠ 0 ∧
    matT2C * jordanBasisMatrix2 = jordanBasisMatrix2 * jordanForm2

/-- 第 2-c 题：`T` 的极小多项式为 `t³ - 4t² + 6t - 4`。 -/
abbrev p2_c_stmt : Prop :=
  minpoly ℝ T2R = minPoly2

/-- 第 2-d 题：`T` 的迹为 `4`。 -/
abbrev p2_d_stmt : Prop :=
  LinearMap.trace ℝ (Fin 3 → ℝ) T2R = 4

/-- 第 2-e 题：`T` 的行列式为 `4`。 -/
abbrev p2_e_stmt : Prop :=
  LinearMap.det T2R = 4

/-- 第 2 题整题：2-a 至 2-e 的合取。 -/
abbrev p2_stmt : Prop :=
  p2_a_stmt ∧ p2_b_stmt ∧ p2_c_stmt ∧ p2_d_stmt ∧ p2_e_stmt

end

end awesome_exams.ma103.final.y2021_fall.p2
