module

public import awesome_exams.ma103.midterm.y2025_spring.p5.defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2025 春期中 第五大题

设 `V = ℝ²ˣ²`，`T(A) = A + Aᵀ`：

- (A) `T` 是线性变换；
- (B) `kernel T` 是子空间，维数为 `1`，一组基为 `{matK}`；
- (C) `T` 在有序基 `(E11, E12, E21, E22)` 下的矩阵表示为 `Mrep`；
- (D) 方程 `T(A) = [[1,2],[2,1]]` 的全部解为 `matA0 + t • matK`。
-/

/-- (A) `T` 满足线性变换的数乘与加法保持性质。 -/
abbrev p5_a_stmt : Prop :=
  ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
    Tmat (c • A + B) = c • Tmat A + Tmat B

/-- (B) `kerT` 恰为核子空间（由 `defs.lean` 中 `LinearMap.ker Tlin` 给出），
`matK` 线性无关、张成 `kerT` 且 `kerT` 的维数为 `1`。 -/
abbrev p5_b_stmt : Prop :=
  LinearIndependent ℝ (![matK] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) ∧
    Submodule.span ℝ (Set.range (![matK] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)) = kerT ∧
    Module.finrank ℝ kerT = 1

/-- (C) 对坐标为 `(a,b,c,d)` 的任意矩阵，其坐标向量经 `Mrep` 乘后恰为 `T` 像矩阵的坐标。
其中第 `j` 列为 `T(basisV j)` 在 `(E11, E12, E21, E22)` 下的坐标。 -/
abbrev p5_c_stmt : Prop :=
  ∀ a b c d : ℝ,
    let y := Mrep.mulVec ![a, b, c, d]
    Tmat (!![a, b; c, d]) = !![y 0, y 1; y 2, y 3] ∧
      ∀ j : Fin 4, Tmat (basisV j) =
        Mrep 0 j • v1 + Mrep 1 j • v2 + Mrep 2 j • v3 + Mrep 3 j • v4

/-- (D) `A + Aᵀ = [[1,2],[2,1]]` 当且仅当存在 `t : ℝ` 使 `A = matA0 + t • matK`。 -/
abbrev p5_d_stmt : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    A + A.transpose = !![1, 2; 2, 1] ↔ ∃ t : ℝ, A = matA0 + t • matK

end

end awesome_exams.ma103.midterm.y2025_spring.p5
