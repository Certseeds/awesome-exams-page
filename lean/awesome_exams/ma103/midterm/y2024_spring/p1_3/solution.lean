module

public import awesome_exams.ma103.midterm.y2024_spring.p1_3.statement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_3

open scoped Matrix

@[expose] public section

private lemma ker_eq_span_of_mem (k : ℝ) {ι : Type} (vs : ι → (Fin 4 → ℝ))
    (hv : ∀ i, Matrix.mulVec (matA k) (vs i) = 0)
    (hker : ∀ x : Fin 4 → ℝ, Matrix.mulVec (matA k) x = 0 →
      x ∈ Submodule.span ℝ (Set.range vs)) :
    LinearMap.ker (Matrix.mulVecLin (matA k)) = Submodule.span ℝ (Set.range vs) := by
  ext x
  constructor
  · intro hx
    exact hker x (by simpa [Matrix.mulVecLin] using hx)
  · intro hx
    have hle : Submodule.span ℝ (Set.range vs) ≤ LinearMap.ker (Matrix.mulVecLin (matA k)) := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change Matrix.mulVecLin (matA k) (vs i) = 0
      simp [Matrix.mulVecLin, hv i]
    exact hle hx

theorem p1_3 : p1_3_stmt := by
  intro k
  set v1 : Fin 4 → ℝ := ![8, -2, 1, 0] with hv1def
  set v2 : Fin 4 → ℝ := ![-13, 5, 0, 1] with hv2def
  have hv2ker : Matrix.mulVec (matA k) v2 = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, v2] <;> norm_num
  constructor
  · intro hfin
    by_contra hk
    have hk' : 3 - k ≠ 0 := by intro h; apply hk; linarith
    have hspan : LinearMap.ker (Matrix.mulVecLin (matA k)) =
        Submodule.span ℝ (Set.range ![v2]) := by
      apply ker_eq_span_of_mem k ![v2]
      · intro i; fin_cases i; exact hv2ker
      · intro x hx
        have e0 : x 0 + 2 * x 1 - 4 * x 2 + 3 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 0
        have e1 : x 0 + 3 * x 1 - 2 * x 2 - 2 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 1
        have e2 : x 0 + 5 * x 1 + (5 - k) * x 2 - 12 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 2
        have hx2 : x 2 = 0 := by
          have hmul : (3 - k) * x 2 = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left hk'
        have hx0 : x 0 = -13 * x 3 := by linarith
        have hx1 : x 1 = 5 * x 3 := by linarith
        have heq : x = (x 3) • v2 := by
          ext i
          fin_cases i <;> simp [v2] <;> linarith
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
    have hv2ne : v2 ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      norm_num [v2] at h0
    have hspan_eq : Submodule.span ℝ (Set.range ![v2]) = ℝ ∙ v2 := by
      congr 1
      ext y
      simp
    rw [hspan, hspan_eq, finrank_span_singleton hv2ne] at hfin
    norm_num at hfin
  · rintro rfl
    have hv1ker : Matrix.mulVec (matA 3) v1 = 0 := by
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, v1] <;> norm_num
    have hv2ker3 : Matrix.mulVec (matA 3) v2 = 0 := by
      simpa using hv2ker
    have hspan : LinearMap.ker (Matrix.mulVecLin (matA 3)) =
        Submodule.span ℝ (Set.range ![v1, v2]) := by
      apply ker_eq_span_of_mem 3 ![v1, v2]
      · intro i
        fin_cases i
        · exact hv1ker
        · exact hv2ker3
      · intro x hx
        have e0 : x 0 + 2 * x 1 - 4 * x 2 + 3 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 0
        have e1 : x 0 + 3 * x 1 - 2 * x 2 - 2 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 1
        have e2 : x 0 + 5 * x 1 + (5 - 3) * x 2 - 12 * x 3 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matA, sub_eq_add_neg, add_assoc]
            using congrFun hx 2
        have heq : x = (x 2) • v1 + (x 3) • v2 := by
          ext i
          fin_cases i <;> simp [v1, v2] <;> linarith
        rw [heq]
        apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))
    have hli : LinearIndependent ℝ ![v1, v2] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrFun hst 0
      have h2 := congrFun hst 2
      simp [v1, v2] at h0 h2
      constructor <;> linarith
    rw [hspan, finrank_span_eq_card hli]
    rfl

end

end awesome_exams.ma103.midterm.y2024_spring.p1_3
