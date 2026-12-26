module

public import awesome_exams.ma103.midterm.y2022_fall.p4.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p4

open scoped Matrix

@[expose] public section

/-!
# 第四大题（线性变换的基、表示矩阵与可逆性）

4-a：`α₁, α₂, α₃` 是否构成 `ℝ³` 的一组基？是（线性无关且张成整个空间）。
4-b：求 `T` 在标准基下的表示矩阵 `A`，即 `repMat`（值为 `[[3,1,-2],[-1,0,1],[-3,-1,3]]`）。
4-c：`A` 是否可逆？可逆，因为其行列式 `1 ≠ 0`。
在域 `ℝ` 上行列式非零等价于矩阵可逆，也等价于 `IsUnit repMat`。
-/

/-- 4-a 题：`α₁, α₂, α₃` 线性无关，且其张成空间为整个 `ℝ³`（即是一组基）。 -/
abbrev p4_1_stmt : Prop :=
  LinearIndependent ℝ ![vecα1, vecα2, vecα3] ∧
    Submodule.span ℝ (Set.range ![vecα1, vecα2, vecα3]) = ⊤

/-- 4-b 题：任意满足 `T αᵢ = valᵢ` 的线性变换 `T` 都等于 `Matrix.mulVecLin repMat`。 -/
abbrev p4_2_stmt : Prop :=
  ∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
    T vecα1 = valα1 → T vecα2 = valα2 → T vecα3 = valα3 →
      T = Matrix.mulVecLin repMat

/-- 4-c 题：表示矩阵 `repMat` 的行列式非零，故可逆。 -/
abbrev p4_3_stmt : Prop :=
  Matrix.det repMat ≠ 0

end

end awesome_exams.ma103.midterm.y2022_fall.p4
