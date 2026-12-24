module

public import awesome_exams.ma212.final.y2019_spring.p3_3.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2019_spring.p3_3

open MeasureTheory

public section

private lemma sampleMin33_le (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    sampleMin33 n hn x ≤ x i := by
  unfold sampleMin33
  exact Finset.inf'_le x (Finset.mem_univ i)

private lemma sampleMin33_attained (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, sampleMin33 n hn x = x i := by
  unfold sampleMin33
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin n)))
    (H := ⟨⟨0, hn⟩, Finset.mem_univ _⟩) x
  exact ⟨i, hi⟩

private lemma exponentialShiftPDF_nonneg (θ y : ℝ) :
    0 ≤ exponentialShiftPDF θ y := by
  unfold exponentialShiftPDF
  split_ifs
  · positivity
  · exact le_rfl

private lemma exponentialShiftPDF_eq_mul (θ y : ℝ) (h : θ ≤ y) :
    exponentialShiftPDF θ y = 2 * Real.exp (-2 * (y - θ)) := by
  unfold exponentialShiftPDF
  rw [if_pos h]

private lemma likelihoodA_pos_of_le_min (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ)
    (θ : ℝ) (hθ : θ ≤ sampleMin33 n hn x) :
    0 < likelihoodA n θ x := by
  unfold likelihoodA
  refine Finset.prod_pos ?_
  intro i _
  rw [exponentialShiftPDF_eq_mul θ (x i) (le_trans hθ (sampleMin33_le n hn x i))]
  positivity

private lemma exponentialShiftPDF_le_of_le (θ m y : ℝ) (hθm : θ ≤ m) (hmy : m ≤ y) :
    exponentialShiftPDF θ y ≤ exponentialShiftPDF m y := by
  have hθy : θ ≤ y := le_trans hθm hmy
  rw [exponentialShiftPDF_eq_mul θ y hθy, exponentialShiftPDF_eq_mul m y hmy]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith

private lemma exponentialShiftPDF_lt_of_lt (θ m y : ℝ) (hθm : θ < m) (hmy : m ≤ y) :
    exponentialShiftPDF θ y < exponentialShiftPDF m y := by
  have hθy : θ ≤ y := le_trans hθm.le hmy
  rw [exponentialShiftPDF_eq_mul θ y hθy, exponentialShiftPDF_eq_mul m y hmy]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  linarith

private lemma measurable_pdfB33 (θ : ℝ) : Measurable (pdfB33 θ) := by
  unfold pdfB33
  have hset : MeasurableSet {x : ℝ | 0 < x ∧ x < θ} := measurableSet_Ioo
  exact Measurable.ite hset (by fun_prop) measurable_const

private lemma measurable_ennreal_pdfB33 (θ : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (pdfB33 θ x)) :=
  (measurable_pdfB33 θ).ennreal_ofReal

private lemma pdfB33_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ pdfB33 θ x := by
  unfold pdfB33
  split_ifs with hx
  · have hx2 : x < θ := hx.2
    have hsub : 0 ≤ θ - x := by linarith
    positivity
  · exact le_rfl

theorem p3_3_1 : p3_3_1_stmt := by
  intro n hn x
  let m := sampleMin33 n hn x
  have hm_le : ∀ i : Fin n, m ≤ x i := fun i => sampleMin33_le n hn x i
  have hm_pos : 0 < likelihoodA n m x := likelihoodA_pos_of_le_min n hn x m le_rfl
  change (∀ θ : ℝ, likelihoodA n θ x ≤ likelihoodA n m x) ∧
    (∀ θ : ℝ, likelihoodA n θ x = likelihoodA n m x → θ = m)
  constructor
  · intro θ
    by_cases hθm : θ ≤ m
    · have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          exponentialShiftPDF θ (x i) ≤ exponentialShiftPDF m (x i) := by
        intro i _
        exact exponentialShiftPDF_le_of_le θ m (x i) hθm (hm_le i)
      have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ exponentialShiftPDF θ (x i) := by
        intro i _
        exact exponentialShiftPDF_nonneg θ (x i)
      unfold likelihoodA
      exact Finset.prod_le_prod₀ h0 hle
    · have hlt : m < θ := lt_of_not_ge hθm
      obtain ⟨i0, hi0⟩ := sampleMin33_attained n hn x
      have hzero : likelihoodA n θ x = 0 := by
        unfold likelihoodA
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        unfold exponentialShiftPDF
        rw [if_neg]
        linarith
      rw [hzero]
      exact le_of_lt hm_pos
  · intro θ hEq
    have hθ_le_m : θ ≤ m := by
      by_contra hnot
      have hlt : m < θ := lt_of_not_ge hnot
      obtain ⟨i0, hi0⟩ := sampleMin33_attained n hn x
      have hzero : likelihoodA n θ x = 0 := by
        unfold likelihoodA
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        unfold exponentialShiftPDF
        rw [if_neg]
        linarith
      rw [hzero] at hEq
      linarith
    by_contra hne
    have hlt : θ < m := lt_of_le_of_ne hθ_le_m hne
    have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 < exponentialShiftPDF θ (x i) := by
      intro i _
      rw [exponentialShiftPDF_eq_mul θ (x i) (le_trans hlt.le (hm_le i))]
      positivity
    have hstrict : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        exponentialShiftPDF θ (x i) < exponentialShiftPDF m (x i) := by
      intro i _
      exact exponentialShiftPDF_lt_of_lt θ m (x i) hlt (hm_le i)
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hprod_lt : likelihoodA n θ x < likelihoodA n m x := by
      unfold likelihoodA
      exact Finset.prod_lt_prod_of_nonempty₀ hpos hstrict hne_univ
    linarith

private lemma firstMomentB33_eq_div (θ : ℝ) (hθ : 0 < θ) :
    firstMomentB33 θ = θ / 3 := by
  unfold firstMomentB33
  rw [measureB33, integral_withDensity_eq_integral_toReal_smul
    (measurable_ennreal_pdfB33 θ)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hto : ∀ x, (ENNReal.ofReal (pdfB33 θ x)).toReal = pdfB33 θ x :=
    fun x => ENNReal.toReal_ofReal (pdfB33_nonneg hθ x)
  simp_rw [hto, smul_eq_mul]
  -- The integrand vanishes outside (0, θ), where it equals a quadratic.
  have hcompl : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) θ → pdfB33 θ x * x = 0 := by
    intro x hx
    unfold pdfB33
    rw [if_neg (by simpa using hx)]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : Set.EqOn (fun x : ℝ => pdfB33 θ x * x)
      (fun x : ℝ => (2 / θ ^ 2) * (θ * x - x ^ 2)) (Set.Ioo 0 θ) := by
    intro x hx
    unfold pdfB33
    change (if 0 < x ∧ x < θ then (2 / θ ^ 2) * (θ - x) else (0 : ℝ)) * x =
      (2 / θ ^ 2) * (θ * x - x ^ 2)
    rw [if_pos ⟨hx.1, hx.2⟩]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.le]
  let c : ℝ := 2 / θ ^ 2
  let F : ℝ → ℝ := fun y => c * (θ * y ^ 2 / 2 - y ^ 3 / 3)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt F (c * (θ * x - x ^ 2)) x := by
    intro x _
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hpoly : HasDerivAt (fun y : ℝ => θ * y ^ 2 / 2 - y ^ 3 / 3)
        (θ * x - x ^ 2) x := by
      convert ((h2.const_mul θ).div_const 2).sub (h3.div_const 3) using 1
      ring
    exact hpoly.const_mul c
  have hint : IntervalIntegrable (fun x : ℝ => c * (θ * x - x ^ 2)) volume 0 θ :=
    (by fun_prop : Continuous fun x : ℝ => c * (θ * x - x ^ 2)).intervalIntegrable 0 θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, c]
  have hθne : θ ≠ 0 := hθ.ne'
  field_simp [hθne]
  ring

theorem p3_3_2 : p3_3_2_stmt := by
  refine ⟨firstMomentB33_eq_div, ?_⟩
  intro n hn x θ hθ
  rw [firstMomentB33_eq_div θ hθ]
  constructor
  · intro h
    unfold momentEstimatorB33
    linarith
  · intro h
    unfold momentEstimatorB33 at h
    rw [h]
    ring

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2⟩

end

end awesome_exams.ma212.final.y2019_spring.p3_3
