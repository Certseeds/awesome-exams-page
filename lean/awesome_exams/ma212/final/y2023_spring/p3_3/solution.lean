module

public import awesome_exams.ma212.final.y2023_spring.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace awesome_exams.ma212.final.y2023_spring.p3_3

public section

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma integral_withDensity_ofReal_eq (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x : ℝ, f x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (f x)).toReal = f x :=
      fun x => ENNReal.toReal_ofReal (hf x)
    simp_rw [htoReal, smul_eq_mul]
  · exact Measurable.ennreal_ofReal hfm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma fX_indicator : fX33 = (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
  ext x
  unfold fX33
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2⟩
    rw [ite_eq_left hx, Set.indicator_of_mem hxmem]
  · have hxnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h => hx ⟨h.1, h.2⟩
    rw [ite_eq_right hx, Set.indicator_of_notMem hxnot]

private lemma fY_indicator : fY33 = (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => Real.exp (-y)) := by
  ext y
  unfold fY33
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, Set.indicator_of_mem hy]
  · rw [ite_eq_right hy, Set.indicator_of_notMem hy]

private lemma fXY_indicator : (fun p : ℝ × ℝ => fXY33 p.1 p.2) =
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ => Real.exp (-p.2)) := by
  ext p
  unfold fXY33
  by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2
  · have hpmem : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
      exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
    rw [ite_eq_left hp, Set.indicator_of_mem hpmem]
  · have hpnot : p ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
      intro hm
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Ioi] at hm
      exact hp ⟨hm.1.1, hm.1.2, hm.2⟩
    rw [ite_eq_right hp, Set.indicator_of_notMem hpnot]

private lemma fX_nonneg (x : ℝ) : 0 ≤ fX33 x := by
  unfold fX33; split_ifs <;> norm_num

private lemma fY_nonneg (y : ℝ) : 0 ≤ fY33 y := by
  unfold fY33; split_ifs <;> positivity

private lemma fXY_nonneg (x y : ℝ) : 0 ≤ fXY33 x y := by
  unfold fXY33; split_ifs <;> positivity

private lemma fX_measurable : Measurable fX33 := by
  rw [fX_indicator]
  exact measurable_const.indicator measurableSet_Icc

private lemma fY_measurable : Measurable fY33 := by
  rw [fY_indicator]
  exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).measurable.indicator measurableSet_Ioi

private lemma fXY_measurable : Measurable (fun p : ℝ × ℝ => fXY33 p.1 p.2) := by
  rw [fXY_indicator]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-p.2)).measurable.indicator
    (measurableSet_Icc.prod measurableSet_Ioi)

private instance muX_prob : IsProbabilityMeasure μX33 := by
  rw [isProbabilityMeasure_iff_real]
  change (volume.withDensity (fun x => ENNReal.ofReal (fX33 x))).real Set.univ = 1
  rw [real_withDensity fX33 fX_nonneg fX_measurable MeasurableSet.univ, setIntegral_univ]
  rw [fX_indicator, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  have hv : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc]; norm_num
  rw [hv, one_mul]

private instance muY_prob : IsProbabilityMeasure μY33 := by
  rw [isProbabilityMeasure_iff_real]
  change (volume.withDensity (fun y => ENNReal.ofReal (fY33 y))).real Set.univ = 1
  rw [real_withDensity fY33 fY_nonneg fY_measurable MeasurableSet.univ, setIntegral_univ]
  rw [fY_indicator, integral_indicator measurableSet_Ioi]
  exact integral_exp_neg_Ioi_zero


private lemma muJoint_eq_withDensity :
    μJoint33 = volume.withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal (fXY33 p.1 p.2)) := by
  unfold μJoint33 μX33 μY33
  rw [prod_withDensity (Measurable.ennreal_ofReal fX_measurable)
    (Measurable.ennreal_ofReal fY_measurable)]
  rw [← Measure.volume_eq_prod ℝ ℝ]
  congr 1
  ext p
  rw [← ENNReal.ofReal_mul (fX_nonneg p.1)]
  congr 1
  unfold fX33 fY33 fXY33
  by_cases h1 : 0 ≤ p.1 ∧ p.1 ≤ 1
  · by_cases h2 : 0 < p.2
    · simp [h1, h2]
    · simp [h1, h2]
  · have hcond : ¬ (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2) := fun h => h1 ⟨h.1, h.2.1⟩
    simp [h1, hcond]

private lemma integral_x_muX : ∫ x : ℝ, x ∂μX33 = 1 / 2 := by
  change ∫ x : ℝ, x ∂(volume.withDensity (fun x => ENNReal.ofReal (fX33 x))) = 1 / 2
  rw [integral_withDensity_ofReal_eq fX33 fX_nonneg fX_measurable (fun x => x)]
  have hfun : (fun x : ℝ => fX33 x * x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => x) := by
    ext x
    rw [fX_indicator]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [hfun, integral_indicator measurableSet_Icc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpow : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    simp
  rw [hpow]

private lemma integral_y_muY : ∫ y : ℝ, y ∂μY33 = 1 := by
  change ∫ y : ℝ, y ∂(volume.withDensity (fun y => ENNReal.ofReal (fY33 y))) = 1
  rw [integral_withDensity_ofReal_eq fY33 fY_nonneg fY_measurable (fun y => y)]
  have hfun : (fun y : ℝ => fY33 y * y) =
      (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => Real.exp (-y) * y) := by
    ext y
    rw [fY_indicator]
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ioi]
  have hrewrite : Set.EqOn (fun y : ℝ => Real.exp (-y) * y)
      (fun y : ℝ => y ^ ((2 : ℝ) - 1) * Real.exp (-(1 * y))) (Set.Ioi 0) := by
    intro y hy
    dsimp only
    have h1 : y ^ ((2 : ℝ) - 1) = y := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have h2 : Real.exp (-(1 * y)) = Real.exp (-y) := by ring_nf
    rw [h1, h2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) one_pos]
  have hgamma : Real.Gamma (2 : ℝ) = 1 := by norm_num
  rw [hgamma]
  norm_num

private lemma integral_xy_joint : ∫ p : ℝ × ℝ, p.1 * p.2 ∂μJoint33 = 1 / 2 := by
  change ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μX33.prod μY33) = 1 / 2
  rw [integral_prod_mul (μ := μX33) (ν := μY33) (fun x : ℝ => x) (fun y : ℝ => y),
    integral_x_muX, integral_y_muY]
  norm_num


private lemma integrable_conv_kernel (z : ℝ) :
    Integrable (fun y : ℝ => fX33 y * fY33 (z - y)) volume := by
  have hmeas : Measurable (fun y : ℝ => fX33 y * fY33 (z - y)) :=
    fX_measurable.mul (fY_measurable.comp (measurable_const.sub measurable_id))
  have hIcc_int : IntegrableOn (fun y : ℝ => fX33 y * fY33 (z - y))
      (Set.Icc (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound ?_ hmeas.aestronglyMeasurable.restrict 1 ?_
    · rw [Real.volume_Icc]
      simp
    · filter_upwards with y
      have hx0 : 0 ≤ fX33 y := fX_nonneg y
      have hx1 : fX33 y ≤ 1 := by unfold fX33; split_ifs <;> norm_num
      have hy0 : 0 ≤ fY33 (z - y) := fY_nonneg _
      have hy1 : fY33 (z - y) ≤ 1 := by
        unfold fY33
        by_cases h : 0 < z - y
        · rw [ite_eq_left h]
          exact Real.exp_le_one_iff.mpr (by linarith)
        · rw [ite_eq_right h]
          norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 hy0)]
      nlinarith
  have hsupp : Function.support (fun y : ℝ => fX33 y * fY33 (z - y)) ⊆
      Set.Icc (0 : ℝ) 1 := by
    intro y hy
    by_contra h
    have hx : fX33 y = 0 := by
      rw [fX_indicator]
      exact Set.indicator_of_notMem h _
    exact hy (by change fX33 y * fY33 (z - y) = 0; rw [hx, zero_mul])
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hIcc_int

private lemma integral_conv_kernel (z : ℝ) :
    ∫ y : ℝ, fX33 y * fY33 (z - y) = fZ33 z := by
  by_cases hz0 : z < 0
  · rw [fZ33, ite_eq_left hz0]
    have hzero : (fun y : ℝ => fX33 y * fY33 (z - y)) = fun _ => (0 : ℝ) := by
      ext y
      unfold fX33 fY33
      by_cases h1 : 0 ≤ y ∧ y ≤ 1
      · have hzy : ¬ (0 < z - y) := by linarith [h1.1]
        rw [ite_eq_left h1, ite_eq_right hzy, one_mul]
      · rw [ite_eq_right h1, zero_mul]
    rw [hzero]
    simp
  · have hz0' : 0 ≤ z := le_of_not_gt hz0
    by_cases hz1 : z ≤ 1
    · rw [fZ33, ite_eq_right hz0, ite_eq_left hz1]
      have hfun : (fun y : ℝ => fX33 y * fY33 (z - y)) =
          (Set.Ico (0 : ℝ) z).indicator (fun y : ℝ => Real.exp (y - z)) := by
        ext y
        by_cases hI : y ∈ Set.Ico (0 : ℝ) z
        · rw [Set.indicator_of_mem hI]
          have hy0 : 0 ≤ y := hI.1
          have hyz : y < z := hI.2
          have hy1 : y ≤ 1 := le_trans (le_of_lt hyz) hz1
          have hcond1 : 0 ≤ y ∧ y ≤ 1 := ⟨hy0, hy1⟩
          have hcond2 : 0 < z - y := by linarith
          unfold fX33 fY33
          rw [ite_eq_left hcond1, ite_eq_left hcond2, one_mul]
          congr 1
          ring
        · rw [Set.indicator_of_notMem hI]
          by_cases hcond1 : 0 ≤ y ∧ y ≤ 1
          · have hnotlt : ¬ y < z := fun hlt => hI ⟨hcond1.1, hlt⟩
            have hcond2 : ¬ (0 < z - y) := by linarith
            unfold fX33 fY33
            rw [ite_eq_left hcond1, ite_eq_right hcond2, mul_zero]
          · unfold fX33
            rw [ite_eq_right hcond1, zero_mul]
      rw [hfun, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hz0']
      have hcomp : (fun y : ℝ => Real.exp (y - z)) = fun y => Real.exp (y + (-z)) := by
        ext y
        rw [sub_eq_add_neg]
      rw [hcomp, intervalIntegral.integral_comp_add_right (fun x : ℝ => Real.exp x) (-z),
        integral_exp]
      simp [Real.exp_neg]
    · have hz1' : 1 < z := lt_of_not_ge hz1
      rw [fZ33, ite_eq_right hz0, ite_eq_right hz1]
      have hfun : (fun y : ℝ => fX33 y * fY33 (z - y)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun y : ℝ => Real.exp (y - z)) := by
        ext y
        by_cases hI : y ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hI]
          have hcond2 : 0 < z - y := by linarith [hI.2, hz1']
          unfold fX33 fY33
          rw [ite_eq_left ⟨hI.1, hI.2⟩, ite_eq_left hcond2, one_mul]
          congr 1
          ring
        · rw [Set.indicator_of_notMem hI]
          have hnot : ¬ (0 ≤ y ∧ y ≤ 1) := fun h => hI ⟨h.1, h.2⟩
          unfold fX33
          rw [ite_eq_right hnot, zero_mul]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcomp : (fun y : ℝ => Real.exp (y - z)) = fun y => Real.exp (y + (-z)) := by
        ext y
        rw [sub_eq_add_neg]
      rw [hcomp, intervalIntegral.integral_comp_add_right (fun x : ℝ => Real.exp x) (-z),
        integral_exp]
      have hexp1 : Real.exp (1 + -z) = Real.exp 1 * Real.exp (-z) := Real.exp_add 1 (-z)
      have hexp0 : Real.exp (0 + -z) = Real.exp (-z) := by simp
      rw [hexp1, hexp0]
      ring

private lemma lconv33 (z : ℝ) :
    ((fun y : ℝ => ENNReal.ofReal (fX33 y)) ⋆ₗ[volume]
      (fun y : ℝ => ENNReal.ofReal (fY33 y))) z = ENNReal.ofReal (fZ33 z) := by
  rw [lconvolution_def]
  have hrew : ∀ y : ℝ, -y + z = z - y := fun y => by ring
  simp_rw [hrew]
  have hprod : ∀ y : ℝ,
      ENNReal.ofReal (fX33 y) * ENNReal.ofReal (fY33 (z - y)) =
        ENNReal.ofReal (fX33 y * fY33 (z - y)) := by
    intro y
    rw [← ENNReal.ofReal_mul (fX_nonneg y)]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_conv_kernel z)
    (ae_of_all _ fun y => mul_nonneg (fX_nonneg y) (fY_nonneg (z - y)))]
  rw [integral_conv_kernel z]

private lemma muZ_eq_withDensity :
    μZ33 = volume.withDensity (fun z : ℝ => ENNReal.ofReal (fZ33 z)) := by
  unfold μZ33 μJoint33 μX33 μY33
  change (volume.withDensity (fun x : ℝ => ENNReal.ofReal (fX33 x))).conv
      (volume.withDensity (fun y : ℝ => ENNReal.ofReal (fY33 y))) =
    volume.withDensity (fun z : ℝ => ENNReal.ofReal (fZ33 z))
  rw [conv_withDensity_eq_lconvolution (μ := volume)
    (Measurable.ennreal_ofReal fX_measurable)
    (Measurable.ennreal_ofReal fY_measurable)]
  congr 1
  ext z
  exact lconv33 z

theorem p3_3_1 : p3_3_1_stmt := ⟨inferInstance, inferInstance, muJoint_eq_withDensity⟩
theorem p3_3_2 : p3_3_2_stmt := integral_xy_joint
theorem p3_3_3 : p3_3_3_stmt := muZ_eq_withDensity
theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.final.y2023_spring.p3_3
