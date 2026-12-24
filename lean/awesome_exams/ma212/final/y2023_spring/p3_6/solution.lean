module

public import awesome_exams.ma212.final.y2023_spring.p3_6.statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.RealSqrt
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace awesome_exams.ma212.final.y2023_spring.p3_6

public section

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma gaussianReal01_eq_withDensity :
    gaussianReal 0 1 = volume.withDensity (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rfl

private lemma gaussian_real_Iic (x : ℝ) :
    (gaussianReal 0 1).real (Set.Iic x) = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  rw [gaussianReal01_eq_withDensity,
    real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
      (measurable_gaussianPDFReal 0 1) measurableSet_Iic]

private lemma gaussian_real_Ioi (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi x) = ∫ y in Set.Ioi x, gaussianPDFReal 0 1 y := by
  rw [gaussianReal01_eq_withDensity,
    real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
      (measurable_gaussianPDFReal 0 1) measurableSet_Ioi]

private lemma exp_neg_two_gt : (13 / 100 : ℝ) < Real.exp (-2) := by
  have he2 : Real.exp 2 < 100 / 13 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hsq]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 13 / 100) (Real.exp_pos 2)).mpr (by
    rw [show ((13 / 100 : ℝ)⁻¹) = 100 / 13 by norm_num]
    exact he2)

private lemma tail_bound_constant : (1 / 20 : ℝ) <
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
  have hsqrt : Real.sqrt (2 * Real.pi) < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 13 / 5)]
    nlinarith [Real.pi_lt_d2]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos_of_pos (by positivity)
  have he := exp_neg_two_gt
  have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) =
      Real.exp (-2) / Real.sqrt (2 * Real.pi) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hrew, lt_div_iff₀ hsqrt_pos]
  nlinarith

private lemma gaussian_tail_gt_one_twentieth :
    (1 / 20 : ℝ) < (gaussianReal 0 1).real (Set.Ioi 1) := by
  let m : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  have hm : (1 / 20 : ℝ) < m := tail_bound_constant
  have hmono : (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) ≤
      (gaussianReal 0 1).real (Set.Ioi 1) := by
    refine measureReal_mono ?_
    intro x hx
    rw [Set.mem_Ioc] at hx
    rw [Set.mem_Ioi]
    exact hx.1
  have hIoc : (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) =
      ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := by
    rw [gaussianReal01_eq_withDensity,
      real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
        (measurable_gaussianPDFReal 0 1) measurableSet_Ioc]
  have hdensity_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioc (1 : ℝ) 2) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ => m) (Set.Ioc (1 : ℝ) 2) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; norm_num)
  have hge : ∫ x in Set.Ioc (1 : ℝ) 2, m ≤
      ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on hconst_int hdensity_int measurableSet_Ioc ?_
    intro x hx
    rw [Set.mem_Ioc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : x ≤ 2 := hx.2
    have hgauss : gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [hgauss]
    have hexp : Real.exp (-2) ≤ Real.exp (-x ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hsinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left hexp hsinv
  have hconst_val : ∫ x in Set.Ioc (1 : ℝ) 2, m ∂volume = m := by
    rw [setIntegral_const, smul_eq_mul]
    have hv : volume.real (Set.Ioc (1 : ℝ) 2) = 1 := by
      rw [measureReal_def, Real.volume_Ioc]
      norm_num
    rw [hv, one_mul]
  have : m ≤ (gaussianReal 0 1).real (Set.Ioi 1) := by
    calc m = ∫ x in Set.Ioc (1 : ℝ) 2, m ∂volume := hconst_val.symm
      _ ≤ ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := hge
      _ = (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) := hIoc.symm
      _ ≤ (gaussianReal 0 1).real (Set.Ioi 1) := hmono
  linarith

private lemma cdf_std_one_lt :
    cdf (gaussianReal 0 1) 1 < 19 / 20 := by
  rw [cdf_eq_real]
  have hcompl : Set.Iic (1 : ℝ) = (Set.Ioi (1 : ℝ))ᶜ := by
    ext x; simp [Set.mem_Iic, Set.mem_Ioi]
  have hreal : (gaussianReal 0 1).real (Set.Iic 1) =
      1 - (gaussianReal 0 1).real (Set.Ioi 1) := by
    rw [hcompl, measureReal_compl (μ := gaussianReal 0 1) measurableSet_Ioi, probReal_univ]
  rw [hreal]
  have htail := gaussian_tail_gt_one_twentieth
  linarith

private lemma sampleMean_data36 : sampleMean36 data36 = 121 / 5 := by
  unfold sampleMean36 data36
  simp [Fin.sum_univ_four]
  norm_num

private lemma zObserved_eq : zObserved36 = 1 / 2 := by
  unfold zObserved36 zStat36
  rw [sampleMean_data36]
  norm_num

private lemma normalQuantile_gt_half : (1 / 2 : ℝ) < normalQuantile36 (19 / 20) := by
  let S : Set ℝ := {x : ℝ | cdf (gaussianReal 0 1) x ≤ 19 / 20}
  have hmem : (1 : ℝ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq]
    exact le_of_lt (cdf_std_one_lt)
  have hbdd : BddAbove S := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop,
        cdf (gaussianReal 0 1) x ∈ Set.Ioi (19 / 20 : ℝ) :=
      (tendsto_cdf_atTop (gaussianReal 0 1)).eventually
        (Ioi_mem_nhds (by norm_num : (19 / 20 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨M, fun y hy => ?_⟩
    by_contra h
    have hlt : M < y := lt_of_not_ge h
    have hc := hM y hlt.le
    rw [Set.mem_Ioi] at hc
    have hy' : cdf (gaussianReal 0 1) y ≤ 19 / 20 := hy
    linarith
  have hle : (1 : ℝ) ≤ normalQuantile36 (19 / 20) := by
    unfold normalQuantile36
    exact le_csSup hbdd hmem
  linarith

theorem p3_6 : p3_6_stmt := by
  refine ⟨sampleMean_data36, zObserved_eq, ?_⟩
  unfold RejectClaim36
  rw [zObserved_eq]
  have hq := normalQuantile_gt_half
  linarith

end

end awesome_exams.ma212.final.y2023_spring.p3_6
