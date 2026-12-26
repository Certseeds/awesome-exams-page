module

public import awesome_exams.ma103.midterm.y2024_spring.p4.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p4

@[expose] public section

/-!
# MA103 2024 春期中 第四大题

题面：给定 `4×5` 矩阵 `A` 与 `b = (3, 2, -5, 10)ᵀ`：

- (A) 求 `A` 的四个基本子空间 `C(A)`、`C(Aᵀ)`、`N(A)`、`N(Aᵀ)` 的各一组基；
- (B) 求方程 `Ax = b` 的完全解（通解）。
-/

/-- (A)-1：列空间 `C(A)` 的一组基为第 2、3、5 列（3 个 `Fin 4 → ℝ` 向量）。 -/
abbrev p4_1_stmt : Prop :=
  LinearIndependent ℝ
      (![![2, 1, 4, -1], ![4, 1, 10, -5], ![6, 3, 2, 7]] : Fin 3 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![2, 1, 4, -1], ![4, 1, 10, -5], ![6, 3, 2, 7]] : Fin 3 → (Fin 4 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA)

/-- (A)-2：行空间 `C(Aᵀ)` 的一组基为 `A` 的前 3 行（3 个 `Fin 5 → ℝ` 向量）。 -/
abbrev p4_2_stmt : Prop :=
  LinearIndependent ℝ
      (![![0, 2, 4, 1, 6], ![0, 1, 1, 1, 3], ![0, 4, 10, 1, 2]] :
        Fin 3 → (Fin 5 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![0, 2, 4, 1, 6], ![0, 1, 1, 1, 3], ![0, 4, 10, 1, 2]] :
          Fin 3 → (Fin 5 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA.transpose)

/-- (A)-3：零空间 `N(A)` 的一组基（`vN1`、`vN2` 两个 `Fin 5 → ℝ` 向量）。 -/
abbrev p4_3_stmt : Prop :=
  LinearIndependent ℝ (![vN1, vN2] : Fin 2 → (Fin 5 → ℝ)) ∧
    Submodule.span ℝ (Set.range (![vN1, vN2] : Fin 2 → (Fin 5 → ℝ))) =
      LinearMap.ker (Matrix.mulVecLin matA)

/-- (A)-4：左零空间 `N(Aᵀ)` 的一组基（`Fin 4 → ℝ` 中的 1 个向量组成的族）。 -/
abbrev p4_4_stmt : Prop :=
  LinearIndependent ℝ (![![-1, -1, 1, 1]] : Fin 1 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ (Set.range (![![-1, -1, 1, 1]] : Fin 1 → (Fin 4 → ℝ))) =
      LinearMap.ker (Matrix.mulVecLin matA.transpose)

/-- (B)：方程 `Ax = b` 的完全解为 `x = x_p + k₁ • v₁ + k₂ • v₂`（`k₁, k₂ : ℝ` 任意）。 -/
abbrev p4_6_stmt : Prop :=
  ∀ x : Fin 5 → ℝ, Matrix.mulVec matA x = vecB ↔
    ∃ k₁ k₂ : ℝ, x = vecXp + k₁ • vN1 + k₂ • vN2

end

end awesome_exams.ma103.midterm.y2024_spring.p4
