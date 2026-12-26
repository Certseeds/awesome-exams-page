module

public import awesome_exams.ma103.midterm.y2025_spring.p2_3.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_3

@[expose] public section

/-!
# MA103 2025 春期中 填空题 2-3

题面：求矩阵 `A = [[1,2,3],[2,4,6],[3,8,7],[5,12,13]]` 的零空间 `N(A)` 的一组基。

答案：`N(A)` 的一组基为单个向量 `(-5, 1, 1)`。
命题断言该向量族线性无关，且其张成的子空间等于 `A.mulVec` 的核（即零空间 `N(A)`）。
-/

/-- 2-3 题：`basisVec` 线性无关且其张成空间等于 `N(A)`。 -/
abbrev p2_3_stmt : Prop :=
  LinearIndependent ℝ basisVec ∧
    Submodule.span ℝ (Set.range basisVec) = LinearMap.ker (Matrix.mulVecLin matA)

end

end awesome_exams.ma103.midterm.y2025_spring.p2_3
