module

public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p4

@[expose] public section

/-- `U` 是线性算子 `T` 的不变子空间。 -/
def IsInvariantSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, T x ∈ U

/-- 由非零向量 `v` 生成的 `T`-循环子空间
`U = span{v, Tv, T²v, ...}`。 -/
def cyclicSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (v : V) : Submodule K V :=
  Submodule.span K (Set.range (fun n : ℕ => (T ^ n) v))

/-- `T` 在不变子空间 `U` 上的限制 `T|_U`（以 `hU : IsInvariantSubspace T U` 作为不变性见证）。 -/
noncomputable def restrictTo {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) (hU : IsInvariantSubspace T U) :
    U →ₗ[K] U :=
  T.restrict hU

/-- 试卷符号约定的特征多项式 `det(T - tI) = (-1)^n charpoly(T)`。 -/
noncomputable def examCharpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) : Polynomial K :=
  Polynomial.C ((-1 : K) ^ Module.finrank K V) * LinearMap.charpoly T

/-- 第 4-c 题中由系数 `a : Fin k → K` 给出的多项式
`(-1)^k (a_0 + a_1 t + ... + a_{k-1} t^{k-1} + t^k)`。 -/
noncomputable def cyclicPoly {K : Type*} [Field K] (k : ℕ) (a : Fin k → K) :
    Polynomial K :=
  Polynomial.C ((-1 : K) ^ k) *
    (Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ))

end

end awesome_exams.ma103.final.y2021_fall.p4
