module

public import awesome_exams.ma103.final.y2022_fall.p5.statement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p5

open scoped Matrix

public section

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))

private lemma p5_a_proof : p5_a_stmt := by
  have hsym : matAᵀ = matA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matA, Matrix.transpose_apply]
  have hquad : ∀ x : Fin 3 → ℝ, quadForm x = dotProduct x (matA *ᵥ x) := by
    intro x
    simp [quadForm, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨hsym, hquad, ?_, ?_, ?_⟩
  · intro A' hA'sym hA'q
    ext i j
    have hdiag : ∀ k : Fin 3, A' k k = matA k k := by
      intro k
      have h1 := (hA'q (Pi.single k 1)).symm.trans (hquad (Pi.single k 1))
      fin_cases k <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
    have hpair : ∀ k l : Fin 3, A' k l + A' l k = matA k l + matA l k := by
      intro k l
      have h1 := (hA'q (Pi.single k 1 + Pi.single l 1)).symm.trans
        (hquad (Pi.single k 1 + Pi.single l 1))
      have hd0 := hdiag 0
      have hd1 := hdiag 1
      have hd2 := hdiag 2
      fin_cases k <;> fin_cases l <;>
        (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
          Pi.single_apply, Fin.isValue, matA, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          at h1 hd0 hd1 hd2 ⊢;
         norm_num at h1 hd0 hd1 hd2 ⊢;
         linarith)
    have hsym' : A' j i = A' i j := congrFun (congrFun hA'sym i) j
    have hsymA : matA j i = matA i j := congrFun (congrFun hsym i) j
    linarith [hpair i j]
  · change Q0ᵀ * Q0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q0, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [sqrt5_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q0, matA, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [sqrt5_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma p5_b_proof : p5_b_stmt := by
  let a : ℝ := Real.sqrt (2023 / 2)
  let b : ℝ := Real.sqrt (2023 / 2)
  let d : ℝ := Real.sqrt (2023 / 3)
  have hapos : 0 < a := Real.sqrt_pos_of_pos (by norm_num)
  have hbpos : 0 < b := Real.sqrt_pos_of_pos (by norm_num)
  have hdpos : 0 < d := Real.sqrt_pos_of_pos (by norm_num)
  have ha2 : a ^ 2 = 2023 / 2 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = 2023 / 2 := Real.sq_sqrt (by norm_num)
  have hd2 : d ^ 2 = 2023 / 3 := Real.sq_sqrt (by norm_num)
  have hQ := p5_a_proof
  obtain ⟨_, hquad, _, hQorth, hQdiag⟩ := hQ
  have hneg_det : matA.det = -12 := by
    norm_num [matA, Matrix.det_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Q0, a, b, d, hQorth, by norm_num, hapos, hbpos, hdpos, ?_⟩
    rw [hQdiag]
    congr 1
    funext i
    fin_cases i
    · change 2 = 2023 / a ^ 2
      rw [ha2]; norm_num
    · change 2 = 2023 / b ^ 2
      rw [hb2]; norm_num
    · change -3 = -(2023 / d ^ 2)
      rw [hd2]; norm_num
  · rintro ⟨Q, a', b', d', hQ', _, ha', hb', hd', hdiag'⟩
    have hdetQ2 : Q.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hQ'
      simpa [Matrix.det_mul, Matrix.det_transpose, sq] using h
    have hdet_eq := congrArg Matrix.det hdiag'
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdet_eq
    have hlhs : Q.det * matA.det * Q.det = -12 := by
      calc Q.det * matA.det * Q.det = Q.det ^ 2 * matA.det := by ring
        _ = 1 * (-12) := by rw [hdetQ2, hneg_det]
        _ = -12 := one_mul _
    rw [hlhs] at hdet_eq
    have hrhs_pos : 0 < (2023 : ℝ) / a' ^ 2 * (-(2023 / b' ^ 2)) * (-(2023 / d' ^ 2)) := by
      have : (2023 : ℝ) / a' ^ 2 * (-(2023 / b' ^ 2)) * (-(2023 / d' ^ 2)) =
          (2023 / a' ^ 2) * (2023 / b' ^ 2) * (2023 / d' ^ 2) := by ring
      rw [this]; positivity
    linarith
  · rintro ⟨Q, a', b', d', hQ', _, ha', hb', hd', hdiag'⟩
    have hdetQ2 : Q.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hQ'
      simpa [Matrix.det_mul, Matrix.det_transpose, sq] using h
    have hdet_eq := congrArg Matrix.det hdiag'
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdet_eq
    have hlhs : Q.det * matA.det * Q.det = -12 := by
      calc Q.det * matA.det * Q.det = Q.det ^ 2 * matA.det := by ring
        _ = 1 * (-12) := by rw [hdetQ2, hneg_det]
        _ = -12 := one_mul _
    rw [hlhs] at hdet_eq
    have hrhs_pos : 0 < (2023 : ℝ) / a' ^ 2 * (2023 / b' ^ 2) * (2023 / d' ^ 2) := by positivity
    linarith

theorem p5_a : p5_a_stmt := p5_a_proof
theorem p5_b : p5_b_stmt := p5_b_proof
theorem p5 : p5_stmt := ⟨p5_a, p5_b⟩

end

end awesome_exams.ma103.final.y2022_fall.p5
