module

public import awesome_exams.ma103.final.y2021_fall.p6.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Polynomial

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p6

open scoped Interval
open MeasureTheory

public section

private lemma integral_comb5 (a0 a1 a2 a3 a4 : ℝ) :
    ∫ x in (-1 : ℝ)..1, (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4) =
      a0 * 2 + a2 * (2 / 3) + a4 * (2 / 5) := by
  let coef : Fin 5 → ℝ := ![a0, a1, a2, a3, a4]
  have hfun : (fun x : ℝ => a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4)
      = fun x => ∑ i : Fin 5, coef i * x ^ (i : ℕ) := by
    funext x
    simp [coef, Fin.sum_univ_five]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp only [Fin.sum_univ_five, intervalIntegral.integral_const_mul, integral_pow]
    norm_num [coef]
  · intro i _
    exact (intervalIntegral.intervalIntegrable_pow (i : ℕ)).const_mul (coef i)

private lemma integral_comb7 (a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 + a5 * x ^ 5 + a6 * x ^ 6) =
      a0 * 2 + a2 * (2 / 3) + a4 * (2 / 5) + a6 * (2 / 7) := by
  let coef : Fin 7 → ℝ := ![a0, a1, a2, a3, a4, a5, a6]
  have hfun : (fun x : ℝ =>
        a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 + a5 * x ^ 5 + a6 * x ^ 6)
      = fun x => ∑ i : Fin 7, coef i * x ^ (i : ℕ) := by
    funext x
    simp [coef, Fin.sum_univ_seven]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp only [Fin.sum_univ_seven, intervalIntegral.integral_const_mul, integral_pow]
    norm_num [coef]
  · intro i _
    exact (intervalIntegral.intervalIntegrable_pow (i : ℕ)).const_mul (coef i)

private lemma eq_sum_degree_le_two {p : Polynomial ℝ} (hp : p.degree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
        Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  have hnat : p.natDegree < 3 := by
    have : p.natDegree ≤ 2 := Polynomial.natDegree_le_iff_degree_le.mpr hp
    omega
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (n := 3) hnat]
  simp [Finset.sum_range_succ]

private lemma eq_sum_degree_le_one {p : Polynomial ℝ} (hp : p.degree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  have hnat : p.natDegree < 2 := by
    have : p.natDegree ≤ 1 := Polynomial.natDegree_le_iff_degree_le.mpr hp
    omega
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (n := 2) hnat]
  simp [Finset.sum_range_succ]

private lemma degree_p6v1_le_two : p6v1.degree ≤ 2 := by
  unfold p6v1
  have hinner : (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)).degree ≤ 2 := by
    have h1 : (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).degree ≤ 2 := by
      calc
        (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C (3 : ℝ)).degree + (Polynomial.X ^ 2).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := by
              gcongr
              · exact Polynomial.degree_C_le
              · exact Polynomial.degree_X_pow_le 2
        _ ≤ 2 := by norm_num
    have h2 : (Polynomial.C (1 : ℝ)).degree ≤ 2 :=
      Polynomial.degree_C_le.trans (by norm_num)
    exact (Polynomial.degree_sub_le_of_le h1 h2).trans (by norm_num)
  calc
    (Polynomial.C (Real.sqrt (5 / 8)) *
        (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))).degree
        ≤ (Polynomial.C (Real.sqrt (5 / 8))).degree +
            (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)).degree :=
          Polynomial.degree_mul_le _ _
    _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le hinner
    _ ≤ 2 := by norm_num

private lemma degree_p6v2_le_one : p6v2.degree ≤ 1 := by
  unfold p6v2
  calc
    (Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X).degree
        ≤ (Polynomial.C (Real.sqrt (3 / 2))).degree + Polynomial.X.degree :=
          Polynomial.degree_mul_le _ _
    _ ≤ 0 + 1 := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_le
    _ ≤ 1 := by norm_num

private lemma degree_p6v3_le_zero : p6v3.degree ≤ 0 := by
  unfold p6v3
  exact Polynomial.degree_C_le

private lemma polyInner_comm (f g : Polynomial ℝ) : polyInner f g = polyInner g f := by
  unfold polyInner
  apply intervalIntegral.integral_congr
  intro x _
  ring

private lemma inner_v1_v1 : polyInner p6v1 p6v1 = 1 := by
  unfold polyInner p6v1
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (Real.sqrt (5 / 8)) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))).eval x *
        (Polynomial.C (Real.sqrt (5 / 8)) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))).eval x)
      (fun x : ℝ =>
        (5 / 8) + 0 * x + ((5 / 8) * (-6)) * x ^ 2 + 0 * x ^ 3 + ((5 / 8) * 9) * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    have hsq : (Real.sqrt (5 / 8)) ^ 2 = (5 / 8 : ℝ) := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 (5 / 8 : ℝ) 0 ((5 / 8) * (-6)) 0 ((5 / 8) * 9)
  rw [h]
  norm_num

private lemma inner_v2_v2 : polyInner p6v2 p6v2 = 1 := by
  unfold polyInner p6v2
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X).eval x *
        (Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X).eval x)
      (fun x : ℝ =>
        0 + 0 * x + ((Real.sqrt (3 / 2)) * (Real.sqrt (3 / 2))) * x ^ 2 +
          0 * x ^ 3 + 0 * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 0 0 ((Real.sqrt (3 / 2)) * (Real.sqrt (3 / 2))) 0 0
  rw [h]
  have hsq : (Real.sqrt (3 / 2)) * (Real.sqrt (3 / 2)) = 3 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  rw [hsq]
  norm_num

private lemma inner_v3_v3 : polyInner p6v3 p6v3 = 1 := by
  unfold polyInner p6v3
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (1 / Real.sqrt 2)).eval x *
        (Polynomial.C (1 / Real.sqrt 2)).eval x)
      (fun x : ℝ =>
        ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) + 0 * x + 0 * x ^ 2 +
          0 * x ^ 3 + 0 * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_C]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) 0 0 0 0
  rw [h]
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [hsq]
  norm_num

private lemma inner_v1_v2 : polyInner p6v1 p6v2 = 0 := by
  unfold polyInner p6v1 p6v2
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (Real.sqrt (5 / 8)) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))).eval x *
        (Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X).eval x)
      (fun x : ℝ =>
        0 + (-(Real.sqrt (5 / 8) * Real.sqrt (3 / 2))) * x + 0 * x ^ 2 +
          (3 * (Real.sqrt (5 / 8) * Real.sqrt (3 / 2))) * x ^ 3 + 0 * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 0 (-(Real.sqrt (5 / 8) * Real.sqrt (3 / 2))) 0
    (3 * (Real.sqrt (5 / 8) * Real.sqrt (3 / 2))) 0
  rw [h]
  norm_num

private lemma inner_v1_v3 : polyInner p6v1 p6v3 = 0 := by
  unfold polyInner p6v1 p6v3
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (Real.sqrt (5 / 8)) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))).eval x *
        (Polynomial.C (1 / Real.sqrt 2)).eval x)
      (fun x : ℝ =>
        (-(Real.sqrt (5 / 8) * (1 / Real.sqrt 2))) + 0 * x +
          (3 * (Real.sqrt (5 / 8) * (1 / Real.sqrt 2))) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 (-(Real.sqrt (5 / 8) * (1 / Real.sqrt 2))) 0
    (3 * (Real.sqrt (5 / 8) * (1 / Real.sqrt 2))) 0 0
  rw [h]
  ring

private lemma inner_v2_v3 : polyInner p6v2 p6v3 = 0 := by
  unfold polyInner p6v2 p6v3
  have hcongr : Set.EqOn
      (fun x : ℝ =>
        (Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X).eval x *
        (Polynomial.C (1 / Real.sqrt 2)).eval x)
      (fun x : ℝ =>
        0 + ((Real.sqrt (3 / 2)) * (1 / Real.sqrt 2)) * x + 0 * x ^ 2 +
          0 * x ^ 3 + 0 * x ^ 4)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb5 0 ((Real.sqrt (3 / 2)) * (1 / Real.sqrt 2)) 0 0 0
  rw [h]
  norm_num

private lemma inner_v2_v1 : polyInner p6v2 p6v1 = 0 := by
  rw [polyInner_comm]
  exact inner_v1_v2

private lemma inner_v3_v1 : polyInner p6v3 p6v1 = 0 := by
  rw [polyInner_comm]
  exact inner_v1_v3

private lemma inner_v3_v2 : polyInner p6v3 p6v2 = 0 := by
  rw [polyInner_comm]
  exact inner_v2_v3

private lemma one_eq_smul_p6v3 : (1 : Polynomial ℝ) = (Real.sqrt 2) • p6v3 := by
  rw [Polynomial.smul_eq_C_mul, p6v3, ← Polynomial.C_mul]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [show Real.sqrt 2 * (1 / Real.sqrt 2) = 1 by field_simp]
  simp

private lemma X_eq_smul_p6v2 :
    Polynomial.X = (Real.sqrt (3 / 2))⁻¹ • p6v2 := by
  rw [Polynomial.smul_eq_C_mul, p6v2, ← mul_assoc, ← Polynomial.C_mul]
  have hs : Real.sqrt (3 / 2) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hs, Polynomial.C_1, one_mul]

private lemma X_sq_eq_smul_p6v1 :
    Polynomial.X ^ 2 = (3 * Real.sqrt (5 / 8))⁻¹ • p6v1 +
      (1 / 3 : ℝ) • (1 : Polynomial ℝ) := by
  have hs : Real.sqrt (5 / 8) ≠ 0 := by positivity
  have hcoef : (3 * Real.sqrt (5 / 8))⁻¹ * Real.sqrt (5 / 8) = 1 / 3 := by
    field_simp [hs]
  have hleft : (3 * Real.sqrt (5 / 8))⁻¹ • p6v1 =
      Polynomial.C ((3 * Real.sqrt (5 / 8))⁻¹) *
        (Polynomial.C (Real.sqrt (5 / 8)) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))) := by
    rw [Polynomial.smul_eq_C_mul, p6v1]
  have hright : (1 / 3 : ℝ) • (1 : Polynomial ℝ) =
      Polynomial.C (1 / 3 : ℝ) := by
    rw [Polynomial.smul_eq_C_mul, mul_one]
  rw [hleft, hright, ← mul_assoc, ← Polynomial.C_mul, hcoef]
  have hfinal : Polynomial.C (1 / 3 : ℝ) *
      (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)) +
      Polynomial.C (1 / 3 : ℝ) = Polynomial.X ^ 2 := by
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, show (1 / 3 : ℝ) * 3 = 1 by norm_num,
      Polynomial.C_1, one_mul, mul_one]
    ring
  exact hfinal.symm

private lemma isOrthonormalBasis_p6V : IsOrthonormalBasis polyInner p6V P2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change p6v1 ∈ P2
      rw [P2, Polynomial.mem_degreeLE]
      exact degree_p6v1_le_two
    · change p6v2 ∈ P2
      rw [P2, Polynomial.mem_degreeLE]
      exact degree_p6v2_le_one.trans (by norm_num)
    · change p6v3 ∈ P2
      rw [P2, Polynomial.mem_degreeLE]
      exact degree_p6v3_le_zero.trans (by norm_num)
  · intro i
    fin_cases i
    · simpa [p6V] using inner_v1_v1
    · simpa [p6V] using inner_v2_v2
    · simpa [p6V] using inner_v3_v3
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [p6V] using inner_v1_v2
    · simpa [p6V] using inner_v1_v3
    · simpa [p6V] using inner_v2_v1
    · exact (hij rfl).elim
    · simpa [p6V] using inner_v2_v3
    · simpa [p6V] using inner_v3_v1
    · simpa [p6V] using inner_v3_v2
    · exact (hij rfl).elim
  · intro p hp
    have hdeg : p.degree ≤ 2 := Polynomial.mem_degreeLE.mp hp
    let S : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ (Set.range p6V)
    have hv1 : p6v1 ∈ S := by
      apply Submodule.subset_span
      exact ⟨(0 : Fin 3), rfl⟩
    have hv2 : p6v2 ∈ S := by
      apply Submodule.subset_span
      exact ⟨(1 : Fin 3), rfl⟩
    have hv3 : p6v3 ∈ S := by
      apply Submodule.subset_span
      exact ⟨(2 : Fin 3), rfl⟩
    have hmono1 : (1 : Polynomial ℝ) ∈ S := by
      have hmem : (Real.sqrt 2) • p6v3 ∈ S := S.smul_mem _ hv3
      rwa [← one_eq_smul_p6v3] at hmem
    have hmonoX : Polynomial.X ∈ S := by
      have hmem : (Real.sqrt (3 / 2))⁻¹ • p6v2 ∈ S := S.smul_mem _ hv2
      rwa [← X_eq_smul_p6v2] at hmem
    have hmonoX2 : Polynomial.X ^ 2 ∈ S := by
      have hmem1 : (3 * Real.sqrt (5 / 8))⁻¹ • p6v1 ∈ S := S.smul_mem _ hv1
      have hmem : (3 * Real.sqrt (5 / 8))⁻¹ • p6v1 +
          (1 / 3 : ℝ) • (1 : Polynomial ℝ) ∈ S :=
        S.add_mem hmem1 (S.smul_mem _ hmono1)
      rwa [← X_sq_eq_smul_p6v1] at hmem
    have hp_eq := eq_sum_degree_le_two hdeg
    have hpS : p ∈ S := by
      rw [hp_eq]
      have hc0 : Polynomial.C (p.coeff 0) ∈ S := by
        simpa [Polynomial.smul_eq_C_mul] using S.smul_mem (p.coeff 0) hmono1
      have hc1 : Polynomial.C (p.coeff 1) * Polynomial.X ∈ S := by
        simpa [Polynomial.smul_eq_C_mul] using S.smul_mem (p.coeff 1) hmonoX
      have hc2 : Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 ∈ S := by
        simpa [Polynomial.smul_eq_C_mul] using S.smul_mem (p.coeff 2) hmonoX2
      exact S.add_mem (S.add_mem hc0 hc1) hc2
    have hpSspan : p ∈ Submodule.span ℝ (Set.range p6V) := hpS
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hpSspan
    obtain ⟨c, hc⟩ := hpSspan
    exact ⟨c, hc.symm⟩

private lemma isOrthonormalBasis_p6U : IsOrthonormalBasis polyInner p6U P1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change p6u1 ∈ P1
      rw [P1, Polynomial.mem_degreeLE]
      simp [p6u1]
    · change p6u2 ∈ P1
      rw [P1, Polynomial.mem_degreeLE]
      have h0 : (Polynomial.C (1 / Real.sqrt 2) : Polynomial ℝ).degree ≤ 0 :=
        Polynomial.degree_C_le
      exact h0.trans (by norm_num)
  · intro i
    fin_cases i
    · simpa [p6U, p6u1, p6v2] using inner_v2_v2
    · simpa [p6U, p6u2, p6v3] using inner_v3_v3
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [p6U, p6u1, p6u2, p6v2, p6v3] using inner_v2_v3
    · simpa [p6U, p6u1, p6u2, p6v2, p6v3] using inner_v3_v2
    · exact (hij rfl).elim
  · intro p hp
    have hdeg : p.degree ≤ 1 := Polynomial.mem_degreeLE.mp hp
    let S : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ (Set.range p6U)
    have hv2 : p6v2 ∈ S := by
      apply Submodule.subset_span
      refine ⟨(0 : Fin 2), ?_⟩
      simp [p6U, p6u1, p6v2]
    have hv3 : p6v3 ∈ S := by
      apply Submodule.subset_span
      refine ⟨(1 : Fin 2), ?_⟩
      simp [p6U, p6u2, p6v3]
    have hmono1 : (1 : Polynomial ℝ) ∈ S := by
      have hmem : (Real.sqrt 2) • p6v3 ∈ S := S.smul_mem _ hv3
      rwa [← one_eq_smul_p6v3] at hmem
    have hmonoX : Polynomial.X ∈ S := by
      have hmem : (Real.sqrt (3 / 2))⁻¹ • p6v2 ∈ S := S.smul_mem _ hv2
      rwa [← X_eq_smul_p6v2] at hmem
    have hp_eq := eq_sum_degree_le_one hdeg
    have hpS : p ∈ S := by
      rw [hp_eq]
      have hc0 : Polynomial.C (p.coeff 0) ∈ S := by
        simpa [Polynomial.smul_eq_C_mul] using S.smul_mem (p.coeff 0) hmono1
      have hc1 : Polynomial.C (p.coeff 1) * Polynomial.X ∈ S := by
        simpa [Polynomial.smul_eq_C_mul] using S.smul_mem (p.coeff 1) hmonoX
      exact S.add_mem hc0 hc1
    have hpSspan : p ∈ Submodule.span ℝ (Set.range p6U) := hpS
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hpSspan
    obtain ⟨c, hc⟩ := hpSspan
    exact ⟨c, hc.symm⟩

theorem p6_a : p6_a_stmt := ⟨isOrthonormalBasis_p6V, isOrthonormalBasis_p6U⟩

private lemma degree_p6bPoly_le_one : p6bPoly.degree ≤ 1 := by
  rw [p6bPoly]
  calc
    (Polynomial.C (3 / 7 : ℝ) * Polynomial.X).degree
        ≤ (Polynomial.C (3 / 7 : ℝ)).degree + Polynomial.X.degree :=
          Polynomial.degree_mul_le _ _
    _ ≤ 0 + 1 := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_le
    _ ≤ 1 := by norm_num

private lemma polyL2Sq_nonneg (f : Polynomial ℝ) : 0 ≤ polyL2Sq f := by
  unfold polyL2Sq
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  positivity

private lemma polyL2Sq_add_eq (f g : Polynomial ℝ) :
    polyL2Sq (f + g) = polyL2Sq f + 2 * polyInner f g + polyL2Sq g := by
  unfold polyL2Sq polyInner
  have hcongr : Set.EqOn
      (fun x : ℝ => (f + g).eval x ^ 2)
      (fun x : ℝ => f.eval x ^ 2 + (2 * (f.eval x * g.eval x) + g.eval x ^ 2))
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    simp only [Polynomial.eval_add]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hf2 : IntervalIntegrable (fun x : ℝ => f.eval x ^ 2) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg2 : IntervalIntegrable (fun x : ℝ => g.eval x ^ 2) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hfg : IntervalIntegrable (fun x : ℝ => 2 * (f.eval x * g.eval x)) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add hf2 (hfg.add hg2)]
  rw [intervalIntegral.integral_add hfg hg2]
  rw [intervalIntegral.integral_const_mul]
  abel

private lemma polyInner_p6b_orth (q : Polynomial ℝ) (hq : q.degree ≤ 1) :
    polyInner (Polynomial.X ^ 5 - p6bPoly) q = 0 := by
  have hq_eq := eq_sum_degree_le_one hq
  unfold polyInner
  have hcongr : Set.EqOn
      (fun x : ℝ => (Polynomial.X ^ 5 - p6bPoly).eval x * q.eval x)
      (fun x : ℝ =>
        0 + (-((3 / 7 : ℝ) * q.coeff 0)) * x + (-((3 / 7 : ℝ) * q.coeff 1)) * x ^ 2 +
          0 * x ^ 3 + 0 * x ^ 4 + q.coeff 0 * x ^ 5 + q.coeff 1 * x ^ 6)
      (Set.uIcc (-1 : ℝ) 1) := by
    intro x _
    change (Polynomial.X ^ 5 - p6bPoly).eval x * q.eval x =
      0 + (-((3 / 7 : ℝ) * q.coeff 0)) * x + (-((3 / 7 : ℝ) * q.coeff 1)) * x ^ 2 +
        0 * x ^ 3 + 0 * x ^ 4 + q.coeff 0 * x ^ 5 + q.coeff 1 * x ^ 6
    conv_lhs => rw [hq_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, p6bPoly]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_comb7 0 (-((3 / 7 : ℝ) * q.coeff 0)) (-((3 / 7 : ℝ) * q.coeff 1))
    0 0 (q.coeff 0) (q.coeff 1)
  rw [h]
  ring

theorem p6_b : p6_b_stmt := by
  have hp_mem : p6bPoly ∈ P1 := by
    rw [P1, Polynomial.mem_degreeLE]
    exact degree_p6bPoly_le_one
  constructor
  · exact hp_mem
  · intro q hq
    have hqdeg : q.degree ≤ 1 := Polynomial.mem_degreeLE.mp hq
    let r : Polynomial ℝ := Polynomial.X ^ 5 - p6bPoly
    let s : Polynomial ℝ := p6bPoly - q
    have hsplit : Polynomial.X ^ 5 - q = r + s := by
      dsimp [r, s]
      ring
    have horth : polyInner r s = 0 := by
      have hs_mem : s ∈ P1 := P1.sub_mem hp_mem hq
      have hsdeg : s.degree ≤ 1 := Polynomial.mem_degreeLE.mp hs_mem
      simpa [r] using polyInner_p6b_orth s hsdeg
    have hadd := polyL2Sq_add_eq r s
    rw [hsplit, hadd, horth]
    have hnonneg : 0 ≤ polyL2Sq s := polyL2Sq_nonneg s
    linarith

private lemma sqrt15_mul_sqrt32 :
    Real.sqrt 15 * Real.sqrt (3 / 2) = 6 * Real.sqrt (5 / 8) := by
  have hL : 0 ≤ Real.sqrt 15 * Real.sqrt (3 / 2) := by positivity
  have hR : 0 ≤ 6 * Real.sqrt (5 / 8) := by positivity
  apply (sq_eq_sq₀ hL hR).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 8)]
  norm_num

private lemma sqrt32_eq :
    Real.sqrt (3 / 2) = Real.sqrt 3 * (1 / Real.sqrt 2) := by
  have hL : 0 ≤ Real.sqrt (3 / 2) := by positivity
  have hR : 0 ≤ Real.sqrt 3 * (1 / Real.sqrt 2) := by positivity
  apply (sq_eq_sq₀ hL hR).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_pow, one_div]
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma deriv_p6v1 :
    Polynomial.derivative p6v1 =
      Polynomial.C (6 * Real.sqrt (5 / 8)) * Polynomial.X := by
  rw [p6v1, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C, sub_zero]
  simp only [Nat.ofNat_nonneg, Real.sqrt_div, Nat.cast_ofNat, map_mul,
    Nat.add_one_sub_one, pow_one]
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  ring_nf

theorem p6_c : p6_c_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · unfold T6 sigma1 p6u1
    rw [deriv_p6v1, ← mul_assoc, ← Polynomial.C_mul, sqrt15_mul_sqrt32]
  · unfold T6 sigma2 p6u2 p6v2
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
    rw [← Polynomial.C_mul, ← sqrt32_eq]
  · unfold T6 p6v3
    rw [Polynomial.derivative_C]

theorem p6 : p6_stmt := ⟨p6_a, p6_b, p6_c⟩

end

end awesome_exams.ma103.final.y2021_fall.p6
