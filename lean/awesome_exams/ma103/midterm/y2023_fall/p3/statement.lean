module

public import awesome_exams.ma103.midterm.y2023_fall.p3.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p3

@[expose] public section

/-!
# MA103 2023 秋期中 第三大题

题面：设 `4×5` 矩阵 `A` 的第 1、2、4 列分别为
`(1,0,-1,2)ᵀ`、`(2,1,1,0)ᵀ`、`(1,1,3,1)ᵀ`，
其简化行阶梯形 `R = !![1,0,1,0,3; 0,1,2,0,1; 0,0,0,1,1; 0,0,0,0,0]`。

- (A) 求 `A` 的四个基本子空间 `C(A)`、`C(Aᵀ)`、`N(A)`、`N(Aᵀ)` 的各一组基；
- (B) 求 `A` 的第三列。

完整矩阵 `matA` 由主元列与非主元列的线性组合关系唯一确定，见 `defs.lean`。
-/

/-- (A)-1：列空间 `C(A)` 的一组基为第 1、2、4 列（3 个 `Fin 4 → ℝ` 向量）。 -/
abbrev p3_1_stmt : Prop :=
  LinearIndependent ℝ
      (![![1, 0, -1, 2], ![2, 1, 1, 0], ![1, 1, 3, 1]] : Fin 3 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![1, 0, -1, 2], ![2, 1, 1, 0], ![1, 1, 3, 1]] : Fin 3 → (Fin 4 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA)

/-- (A)-2：行空间 `C(Aᵀ)` 的一组基为 `R` 的三个非零行（3 个 `Fin 5 → ℝ` 向量）。 -/
abbrev p3_2_stmt : Prop :=
  LinearIndependent ℝ
      (![![1, 0, 1, 0, 3], ![0, 1, 2, 0, 1], ![0, 0, 0, 1, 1]] : Fin 3 → (Fin 5 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![1, 0, 1, 0, 3], ![0, 1, 2, 0, 1], ![0, 0, 0, 1, 1]] :
          Fin 3 → (Fin 5 → ℝ))) =
      LinearMap.range (Matrix.mulVecLin matA.transpose)

/-- (A)-3：零空间 `N(A)` 的一组基（`Fin 5 → ℝ` 中的 2 个向量）。 -/
abbrev p3_3_stmt : Prop :=
  LinearIndependent ℝ
      (![![-1, -2, 1, 0, 0], ![-3, -1, 0, -1, 1]] : Fin 2 → (Fin 5 → ℝ)) ∧
    Submodule.span ℝ
        (Set.range (![![-1, -2, 1, 0, 0], ![-3, -1, 0, -1, 1]] : Fin 2 → (Fin 5 → ℝ))) =
      LinearMap.ker (Matrix.mulVecLin matA)

/-- (A)-4：左零空间 `N(Aᵀ)` 的一组基（`Fin 4 → ℝ` 中的 1 个向量组成的族）。 -/
abbrev p3_4_stmt : Prop :=
  LinearIndependent ℝ (![![-5, 13, -3, 1]] : Fin 1 → (Fin 4 → ℝ)) ∧
    Submodule.span ℝ (Set.range (![![-5, 13, -3, 1]] : Fin 1 → (Fin 4 → ℝ))) =
      LinearMap.ker (Matrix.mulVecLin matA.transpose)

/-- (B)：第三列等于 `c1 + 2 • c2`，即向量 `(5, 2, 1, 2)ᵀ`。 -/
abbrev p3_5_stmt : Prop :=
  (fun i : Fin 4 => matA i 2) = (fun i : Fin 4 => matA i 0) + (2 : ℝ) • (fun i => matA i 1) ∧
    (fun i : Fin 4 => matA i 2) = ![5, 2, 1, 2]

end

end awesome_exams.ma103.midterm.y2023_fall.p3
