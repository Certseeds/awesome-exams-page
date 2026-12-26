module

public import awesome_exams.ma103.midterm.y2020_unknown.p4.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p4

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第四大题（四个基本子空间的基）

四个基本子空间用矩阵乘向量线性映射的值域与核刻画：
- `C(A)` = `LinearMap.range (Matrix.mulVecLin matA)`；
- `N(A)` = `LinearMap.ker (Matrix.mulVecLin matA)`；
- `C(Aᵀ)` = `LinearMap.range (Matrix.mulVecLin matAᵀ)`；
- `N(Aᵀ)` = `LinearMap.ker (Matrix.mulVecLin matAᵀ)`。

向量族 `b` 是一组基等价于 `b` 线性无关且张成空间等于对应子空间。
-/

/-- 子命题 1：`colBasis` 是列空间 `C(A)` 的一组基。 -/
abbrev p4_1_stmt : Prop :=
  LinearIndependent ℝ colBasis ∧
    Submodule.span ℝ (Set.range colBasis) = LinearMap.range (Matrix.mulVecLin matA)

/-- 子命题 2：`nullBasis` 是零空间 `N(A)` 的一组基。 -/
abbrev p4_2_stmt : Prop :=
  LinearIndependent ℝ nullBasis ∧
    Submodule.span ℝ (Set.range nullBasis) = LinearMap.ker (Matrix.mulVecLin matA)

/-- 子命题 3：`rowBasis` 是行空间 `C(Aᵀ)` 的一组基。 -/
abbrev p4_3_stmt : Prop :=
  LinearIndependent ℝ rowBasis ∧
    Submodule.span ℝ (Set.range rowBasis) = LinearMap.range (Matrix.mulVecLin matAᵀ)

/-- 子命题 4：`leftNullBasis` 是左零空间 `N(Aᵀ)` 的一组基。 -/
abbrev p4_4_stmt : Prop :=
  LinearIndependent ℝ leftNullBasis ∧
    Submodule.span ℝ (Set.range leftNullBasis) = LinearMap.ker (Matrix.mulVecLin matAᵀ)

/-- 第四大题命题：四组向量族依次为四个基本子空间的基。 -/
abbrev p4_stmt : Prop := p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt ∧ p4_4_stmt

end

end awesome_exams.ma103.midterm.y2020_unknown.p4
