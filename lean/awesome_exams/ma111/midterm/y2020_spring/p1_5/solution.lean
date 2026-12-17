module

public import awesome_exams.ma111.midterm.y2020_spring.p1_5.statement
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_5

public section

/-- 对称双线性型空间 `SymForm K V` 与 `Sym2 (Fin n) → K` 之间的线性等价：
在基 `b` 下取出双线性型的矩阵（由 `IsSymm` 知其为对称矩阵），
再把对称矩阵看成一个无序二元组上的函数。 -/
private noncomputable def symFormEquivSym2 {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) :
    SymForm K V ≃ₗ[K] (Sym2 (Fin n) → K) where
  toFun B :=
    Sym2.lift ⟨fun i j => LinearMap.BilinForm.toMatrix b B.1 i j, by
      intro i j
      have h : (LinearMap.BilinForm.toMatrix b B.1).IsSymm :=
        (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2 B.2
      exact (h.apply i j).symm⟩
  invFun f :=
    ⟨Matrix.toBilin b (Matrix.of fun i j => f s(i, j)),
      (Matrix.isSymm_toBilin_iff_isSymm b).2
        (Matrix.IsSymm.ext fun i j => congrArg f (Sym2.eq_swap (a := j) (b := i)))⟩
  map_add' B₁ B₂ := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp [Sym2.lift_mk, Pi.add_apply]
  map_smul' a B := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp [Sym2.lift_mk, Pi.smul_apply]
  left_inv B := by
    apply Subtype.ext
    apply (LinearMap.BilinForm.toMatrix b).injective
    rw [LinearMap.BilinForm.toMatrix_toBilin]
    ext i j
    simp only [Matrix.of_apply, Sym2.lift_mk, LinearMap.BilinForm.toMatrix_apply]
  right_inv f := by
    funext z
    induction z using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      rw [LinearMap.BilinForm.toMatrix_toBilin]
      simp only [Matrix.of_apply]

theorem p1_5 : p1_5_stmt := by
  intro K _ V _ _ _ n hdim
  let b : Module.Basis (Fin n) K V := Module.finBasisOfFinrankEq K V hdim
  let e : SymForm K V ≃ₗ[K] (Sym2 (Fin n) → K) := symFormEquivSym2 b
  calc
    Module.finrank K (SymForm K V) = Module.finrank K (Sym2 (Fin n) → K) :=
      LinearEquiv.finrank_eq e
    _ = Fintype.card (Sym2 (Fin n)) := Module.finrank_fintype_fun_eq_card K
    _ = Nat.choose (n + 1) 2 := by rw [Sym2.card, Fintype.card_fin]
    _ = n * (n + 1) / 2 := by
      rw [Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm]

end

end awesome_exams.ma111.midterm.y2020_spring.p1_5
