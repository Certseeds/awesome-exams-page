module

public import awesome_exams.ma103.midterm.y2025_spring.p2_2.statement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_2

open scoped Matrix

public section

theorem p2_2 : p2_2_stmt := by
  intro t
  constructor
  · rintro ⟨B, hBne, hB⟩
    obtain ⟨i0, j0, hij⟩ : ∃ i j, B i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hBne (Matrix.ext h)
    set v : Fin 3 → ℝ := fun k => B k j0 with hvdef
    have hvne : v ≠ 0 := by
      intro h
      apply hij
      exact congrFun h i0
    have hvzero : (matA t).mulVec v = 0 := by
      funext k
      have hk := congrFun (congrFun hB k) j0
      rw [Matrix.mul_apply] at hk
      exact hk
    have hdet : (matA t).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hvzero⟩
    rw [Matrix.det_fin_three] at hdet
    simp [matA] at hdet
    ring_nf at hdet
    linarith
  · intro ht
    rw [ht]
    refine ⟨!![0, 0, 0; 1, 0, 0; 1, 0, 0], ?_, ?_⟩
    · intro h
      have h10 := congrFun (congrFun h 1) 0
      norm_num at h10
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matA, Matrix.mul_apply, Fin.sum_univ_three]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_2
