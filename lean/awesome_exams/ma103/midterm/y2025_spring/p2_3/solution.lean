module

public import awesome_exams.ma103.midterm.y2025_spring.p2_3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_3

open scoped Matrix

public section

theorem p2_3 : p2_3_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • (![-5, 1, 1] : Fin 3 → ℝ) = 0 := by
      simpa [basisVec, Fin.sum_univ_one] using hg
    have h1 := congrFun hg' 1
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h1
    fin_cases i
    exact h1
  · have hspan : Submodule.span ℝ (Set.range basisVec) = ℝ ∙ (![-5, 1, 1] : Fin 3 → ℝ) := by
      have hr : Set.range basisVec = ({![-5, 1, 1]} : Set (Fin 3 → ℝ)) := by
        rw [Set.range_unique]
        rfl
      rw [hr]
    rw [hspan]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have hx' : x = (![-5, 1, 1] : Fin 3 → ℝ) := Set.mem_singleton_iff.mp hx
      subst hx'
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext k
      fin_cases k <;> norm_num [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have h0 := congrFun hx 0
      have h2 := congrFun hx 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matA] at h0 h2
      rw [Submodule.mem_span_singleton]
      refine ⟨x 2, ?_⟩
      funext k
      fin_cases k <;> simp <;> linarith

end

end awesome_exams.ma103.midterm.y2025_spring.p2_3
