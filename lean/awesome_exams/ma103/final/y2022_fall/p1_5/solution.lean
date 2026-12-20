module

public import awesome_exams.ma103.final.y2022_fall.p1_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_5

open scoped Matrix

public section

private lemma not_congruent_of_det_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det = 0) :
    ¬ IsCongruentToIdentity M := by
  rintro ⟨P, hPdet, hPMP⟩
  have h := congrArg Matrix.det hPMP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hdet] at h
  simp at h

private lemma not_congruent_of_det_neg {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det < 0) :
    ¬ IsCongruentToIdentity M := by
  rintro ⟨P, hPdet, hPMP⟩
  have h := congrArg Matrix.det hPMP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h' : (P.det * P.det) * M.det = 1 := by
    calc (P.det * P.det) * M.det = P.det * M.det * P.det := by ring
      _ = 1 := h
  have hpos : 0 < P.det * P.det := mul_self_pos.mpr hPdet
  have hneg : (P.det * P.det) * M.det < 0 := mul_neg_of_pos_of_neg hpos hdet
  linarith

private lemma det_matA : matA.det = 0 := by
  norm_num [matA, Matrix.det_fin_three]

private lemma det_matC : matC.det = -38 := by
  norm_num [matC, Matrix.det_fin_three]

private lemma det_matD : matD.det = 0 := by
  norm_num [matD, Matrix.det_fin_three]

private lemma matB_congruent : IsCongruentToIdentity matB := by
  let s : ℝ := Real.sqrt 3
  let t : ℝ := Real.sqrt (20 / 3)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, -2 / s, -5 / (3 * t);
       0, 1 / s, 1 / (3 * t);
       0, 0, 1 / t]
  have hPBP : Pᵀ * matB * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, matB, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs, ht] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 20 / 3 by norm_num)]
  refine ⟨P, ?_, hPBP⟩
  intro h0
  have h := congrArg Matrix.det hPBP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [h0] at h
  simp at h

theorem p1_5 : p1_5_stmt := by
  refine ⟨matB_congruent, ?_, ?_, ?_⟩
  · exact not_congruent_of_det_zero det_matA
  · have hneg : matC.det < 0 := by rw [det_matC]; norm_num
    exact not_congruent_of_det_neg hneg
  · exact not_congruent_of_det_zero det_matD

end

end awesome_exams.ma103.final.y2022_fall.p1_5
