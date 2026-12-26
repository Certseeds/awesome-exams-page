module

public import awesome_exams.ma117.midterm.y2019_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p8

@[expose] public section

open MeasureTheory Set


private lemma lintegral_Ioc_ofReal {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma region8_measurable : MeasurableSet region8 := by
  have hf : Measurable fun x : ℝ => x ^ 2 / 4 := by fun_prop
  have hg : Measurable fun x : ℝ =>
      if x ≤ 1 then (1 : ℝ) + Real.sqrt x else 3 - x := by
    apply Measurable.ite (measurableSet_le measurable_id measurable_const)
    · fun_prop
    · fun_prop
  have h := measurableSet_region_between_cc (α := ℝ) (s := Icc (0 : ℝ) 2) hf hg measurableSet_Icc
  simpa only [region8, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc] using h

private lemma section8 {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    volume (Prod.mk x ⁻¹' region8) =
      (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 + Real.sqrt x - x ^ 2 / 4)) x +
      (Ioc (1 : ℝ) 2).indicator (fun x => ENNReal.ofReal (3 - x - x ^ 2 / 4)) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 2
  · rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have hle : x ≤ 1 := hlt.le
      have hmem1 : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hle⟩
      have hnot2 : x ∉ Ioc (1 : ℝ) 2 := fun h => by linarith [h.1]
      have hset : Prod.mk x ⁻¹' region8 = Icc (x ^ 2 / 4) (1 + Real.sqrt x) := by
        ext y
        simp [region8, hx.1, hx.2, hle]
      rw [hset, Real.volume_Icc]
      have hf : (1 + Real.sqrt x) - x ^ 2 / 4 = 1 + Real.sqrt x - x ^ 2 / 4 := by ring
      rw [hf]
      simp [Set.indicator, hmem1, hnot2]
    · have hle : ¬ x ≤ 1 := by linarith
      have hmem2 : x ∈ Ioc (1 : ℝ) 2 := ⟨hgt, hx.2⟩
      have hnot1 : x ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
      have hset : Prod.mk x ⁻¹' region8 = Icc (x ^ 2 / 4) (3 - x) := by
        ext y
        simp [region8, hx.1, hx.2, hle]
      rw [hset, Real.volume_Icc]
      have hf : (3 - x) - x ^ 2 / 4 = 3 - x - x ^ 2 / 4 := by ring
      rw [hf]
      simp [Set.indicator, hmem2, hnot1]
  · have hnotmem : x ∉ Icc (0 : ℝ) 2 := hx
    have hnot1 : x ∉ Ioc (0 : ℝ) 1 := fun h => hnotmem ⟨h.1.le, h.2.trans (by norm_num)⟩
    have hnot2 : x ∉ Ioc (1 : ℝ) 2 := fun h => hnotmem ⟨by linarith [h.1], h.2⟩
    have hnotmem' : ¬ (0 ≤ x ∧ x ≤ 2) := by simpa [Set.mem_Icc] using hnotmem
    have hempty : Prod.mk x ⁻¹' region8 = ∅ := by
      ext y
      rw [Set.mem_preimage, Set.mem_empty_iff_false]
      constructor
      · intro hy
        simp only [region8, Set.mem_ofPred_eq] at hy
        exact hnotmem' ⟨hy.1, hy.2.1⟩
      · intro h
        exact h.elim
    rw [hempty, measure_empty]
    simp [Set.indicator, hnot1, hnot2]

private lemma integral_f1 :
    (∫ x in (0 : ℝ)..1, (1 + Real.sqrt x - x ^ 2 / 4)) = 19 / 12 := by
  have hcongr : Set.EqOn (fun x : ℝ => 1 + Real.sqrt x - x ^ 2 / 4)
      (fun x : ℝ => 1 + x ^ ((1 : ℝ) / 2) - x ^ 2 / 4) (uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp only [Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u + (2 / 3) * u ^ ((3 : ℝ) / 2) - u ^ 3 / 12)
        (1 + x ^ ((1 : ℝ) / 2) - x ^ 2 / 4) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
    have h2 : HasDerivAt (fun u : ℝ => u ^ ((3 : ℝ) / 2))
        (((3 : ℝ) / 2) * x ^ ((3 : ℝ) / 2 - 1)) x :=
      Real.hasDerivAt_rpow_const (x := x) (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
    have h2' : HasDerivAt (fun u : ℝ => (2 / 3) * u ^ ((3 : ℝ) / 2))
        ((2 / 3) * (((3 : ℝ) / 2) * x ^ ((3 : ℝ) / 2 - 1))) x := h2.const_mul (2 / 3)
    have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 12) ((3 * x ^ 2) / 12) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 12
    have hd := (h1.add h2').sub h3
    convert hd using 1
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 1 + x ^ ((1 : ℝ) / 2) - x ^ 2 / 4)
      volume (0 : ℝ) 1 := by
    have hc : Continuous (fun x : ℝ => 1 + x ^ ((1 : ℝ) / 2) - x ^ 2 / 4) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [Real.zero_rpow]

private lemma integral_f2 :
    (∫ x in (1 : ℝ)..2, (3 - x - x ^ 2 / 4)) = 11 / 12 := by
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ => 3 * u - u ^ 2 / 2 - u ^ 3 / 12)
        (3 - x - x ^ 2 / 4) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => 3 * u) 3 x := by
      simpa using (hasDerivAt_id' x).const_mul 3
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * x) / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 12) ((3 * x ^ 2) / 12) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 12
    have hd := (h1.sub h2).sub h3
    convert hd using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 3 - x - x ^ 2 / 4)
      volume (1 : ℝ) 2 := by
    have hc : Continuous (fun x : ℝ => 3 - x - x ^ 2 / 4) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

theorem p8 : p8_stmt := by
  unfold p8_stmt
  have hmeas : MeasurableSet region8 := region8_measurable
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' region8) =
      (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 + Real.sqrt x - x ^ 2 / 4)) x +
      (Ioc (1 : ℝ) 2).indicator (fun x => ENNReal.ofReal (3 - x - x ^ 2 / 4)) x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff]; simp,
      show ∀ᵐ x : ℝ, x ≠ 1 by rw [ae_iff]; simp] with x hx0 hx1
    exact section8 hx0 hx1
  rw [lintegral_congr_ae hsec]
  let F1 : ℝ → ENNReal := (Ioc (0 : ℝ) 1).indicator
    (fun x => ENNReal.ofReal (1 + Real.sqrt x - x ^ 2 / 4))
  let F2 : ℝ → ENNReal := (Ioc (1 : ℝ) 2).indicator
    (fun x => ENNReal.ofReal (3 - x - x ^ 2 / 4))
  have hm1 : Measurable F1 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  have hm2 : Measurable F2 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  change ∫⁻ x, (F1 x + F2 x) = _
  rw [lintegral_add_left hm1]
  have hI1 : ∫⁻ x, F1 x = ENNReal.ofReal (19 / 12) := by
    rw [show ∫⁻ x, F1 x = ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (1 + Real.sqrt x - x ^ 2 / 4) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => 1 + Real.sqrt x - x ^ 2 / 4) := by fun_prop
    have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + Real.sqrt x - x ^ 2 / 4 := by
      intro x hx
      have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith [sq_nonneg x, hx.1, hx.2, hs]
    rw [lintegral_Ioc_ofReal (by norm_num : (0 : ℝ) ≤ 1) hf hnn, integral_f1]
  have hI2 : ∫⁻ x, F2 x = ENNReal.ofReal (11 / 12) := by
    rw [show ∫⁻ x, F2 x = ∫⁻ x in Ioc (1 : ℝ) 2,
        ENNReal.ofReal (3 - x - x ^ 2 / 4) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => 3 - x - x ^ 2 / 4) := by fun_prop
    have hnn : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ 3 - x - x ^ 2 / 4 := by
      intro x hx
      nlinarith [hx.1, hx.2]
    rw [lintegral_Ioc_ofReal (by norm_num : (1 : ℝ) ≤ 2) hf hnn, integral_f2]
  rw [hI1, hI2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num

end

end awesome_exams.ma117.midterm.y2019_fall.p8
