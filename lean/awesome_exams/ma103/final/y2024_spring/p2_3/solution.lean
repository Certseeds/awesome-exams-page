module

public import awesome_exams.ma103.final.y2024_spring.p2_3.statement

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p2_3

open scoped Matrix

public section

private lemma aeval_poly_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hpoly : SatisfiesPoly A) :
    Polynomial.aeval A
      ((Polynomial.X - Polynomial.C (1 : ℝ) : Polynomial ℝ) *
        (Polynomial.X - Polynomial.C (-5 : ℝ))) = 0 := by
  have hpoly' : A * A + (4 : ℝ) • A - (5 : ℝ) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := hpoly
  have hfac : (A - (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      (A - ((-5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
      A * A + (4 : ℝ) • A - (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    calc
      (A - (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (A - ((-5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
          = (A - 1) * A - (A - 1) * ((-5 : ℝ) • 1) := by rw [mul_sub]
      _ = A * A - 1 * A - (A * ((-5 : ℝ) • 1) - 1 * ((-5 : ℝ) • 1)) := by
            rw [sub_mul, sub_mul]
      _ = A * A - A - (((-5 : ℝ) • A) - ((-5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
            rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
            simp
      _ = A * A + (4 : ℝ) • A - (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            module
  have h_l : Polynomial.aeval A (Polynomial.X - Polynomial.C (1 : ℝ)) =
      A - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      one_smul]
  have h_r : Polynomial.aeval A (Polynomial.X - Polynomial.C (-5 : ℝ)) =
      A - ((-5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [map_mul, h_l, h_r, hfac, hpoly']

private lemma not_mem_range (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : A.det = -5) (hpoly : SatisfiesPoly A) :
    A ∉ (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ)).range := by
  rintro ⟨c, hc⟩
  have hscalar : A = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
  have hcpoly : c ^ 2 + 4 * c - 5 = 0 := by
    have hpoly' : A * A + (4 : ℝ) • A - (5 : ℝ) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := hpoly
    rw [hscalar] at hpoly'
    have hentry : c * c + 4 * c - 5 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hpoly' 0) 0
    nlinarith [hentry]
  have hdetc : c ^ 3 = -5 := by
    have hd := hdet
    rw [hscalar, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hd
    simpa using hd
  have hc_or : c = 1 ∨ c = -5 := by
    have hfac : (c - 1) * (c + 5) = 0 := by nlinarith [hcpoly]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hc_or with rfl | hc5
  · norm_num at hdetc
  · rw [hc5] at hdetc
    norm_num at hdetc

theorem p2_3 : p2_3_stmt := by
  intro A hdet hpoly
  let p : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-5))
  have hzero : Polynomial.aeval A p = 0 := by
    simpa [p] using aeval_poly_eq_zero A hpoly
  have hint : IsIntegral ℝ A := Matrix.isIntegral A
  have hm_dvd_p : minpoly ℝ A ∣ p := minpoly.dvd ℝ A hzero
  have hp_monic : p.Monic :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).mul (Polynomial.monic_X_sub_C (-5 : ℝ))
  have hnotmem : A ∉ (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ)).range :=
    not_mem_range A hdet hpoly
  have hmin_deg : 2 ≤ (minpoly ℝ A).natDegree :=
    (minpoly.two_le_natDegree_iff hint).mpr hnotmem
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    have h1n : Polynomial.X - Polynomial.C (1 : ℝ) ≠ 0 :=
      (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
    have h2n : Polynomial.X - Polynomial.C (-5 : ℝ) ≠ 0 :=
      (Polynomial.monic_X_sub_C (-5 : ℝ)).ne_zero
    rw [Polynomial.natDegree_mul h1n h2n, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hmin_deg_le : (minpoly ℝ A).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd hm_dvd_p hp_ne
  have hp_deg_le_min : p.natDegree ≤ (minpoly ℝ A).natDegree := by
    rw [hp_deg]
    exact hmin_deg
  have hmin_eq_p : minpoly ℝ A = p :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp_monic
      hm_dvd_p hp_deg_le_min).symm
  have hchar_dvd_p : p ∣ A.charpoly := by
    rw [← hmin_eq_p]
    exact Matrix.minpoly_dvd_charpoly A
  obtain ⟨q, hq⟩ := hchar_dvd_p
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact A.charpoly_monic.ne_zero hq
  have hpq_monic : (p * q).Monic := by
    rw [← hq]
    exact A.charpoly_monic
  have hq_monic : q.Monic := hp_monic.of_mul_monic_left hpq_monic
  have hq_deg : q.natDegree = 1 := by
    have hdeg_char : A.charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      norm_num
    rw [hq, Polynomial.natDegree_mul hp_ne hq_ne, hp_deg] at hdeg_char
    omega
  have hq_form : q = Polynomial.X + Polynomial.C (q.coeff 0) :=
    hq_monic.eq_X_add_C hq_deg
  have hchar_coeff0 : A.charpoly.coeff 0 = 5 := by
    have h := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin, hdet] at h
    norm_num at h
    linarith
  have hp_coeff0 : p.coeff 0 = -5 := by
    have hp_eval : p.eval 0 = -5 := by simp [p]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hp_eval
  have hq_coeff0 : q.coeff 0 = -1 := by
    have heval : A.charpoly.eval 0 = p.eval 0 * q.eval 0 := by
      rw [hq, Polynomial.eval_mul]
    rw [← Polynomial.coeff_zero_eq_eval_zero, hchar_coeff0,
      ← Polynomial.coeff_zero_eq_eval_zero, hp_coeff0,
      ← Polynomial.coeff_zero_eq_eval_zero] at heval
    nlinarith
  have hq_eq : q = Polynomial.X - Polynomial.C 1 := by
    rw [hq_form, hq_coeff0]
    simp [sub_eq_add_neg]
  rw [hq, hq_eq]
  dsimp [p]
  ring

end

end awesome_exams.ma103.final.y2024_spring.p2_3
