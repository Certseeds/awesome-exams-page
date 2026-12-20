module

public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_c

@[expose] public section

/-- 本题采用试卷约定的特征多项式符号：对 `n = dim V` 维空间上的算子 `T`，
这里定义为 `det(T - t I) = (-1)^n det(t I - T) = (-1)^n · charpoly(T)`，
其首项系数为 `(-1)^n`（与题面及 4-c 的 `(-1)^k` 约定一致）。 -/
noncomputable def examCharpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) : Polynomial K :=
  Polynomial.C ((-1 : K) ^ Module.finrank K V) * LinearMap.charpoly T

end

end awesome_exams.ma103.final.y2021_fall.p1_c
