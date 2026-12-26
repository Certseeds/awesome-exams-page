module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_5.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_5

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma jointPDF35_nonneg (x y : ℝ) : 0 ≤ jointPDF35 x y := by
  unfold jointPDF35
  split_ifs with hc
  · have : 0 < x + y := by linarith [hc.1, hc.2.2.1]
    positivity
  · rfl

private lemma jointPDF35_meas : Measurable (fun p : ℝ × ℝ => jointPDF35 p.1 p.2) := by
  have hcond : MeasurableSet
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1} := by measurability
  unfold jointPDF35
  exact Measurable.ite hcond (by fun_prop) measurable_const

private lemma jointPDF35_bound (p : ℝ × ℝ) :
    ‖jointPDF35 p.1 p.2‖ ≤
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ : ℝ × ℝ => (4 : ℝ)) p := by
  rw [Real.norm_eq_abs]
  by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hp]
    unfold jointPDF35
    split_ifs with hc
    · have hpos : 0 ≤ 2 * (p.1 + p.2) := by linarith [hc.1, hc.2.2.1]
      rw [abs_of_nonneg hpos]
      linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    · simp
  · rw [Set.indicator_of_notMem hp]
    unfold jointPDF35
    split_ifs with hc
    · exfalso
      apply hp
      exact ⟨⟨le_of_lt hc.1, le_of_lt hc.2.1⟩,
        ⟨le_of_lt hc.2.2.1, le_of_lt (lt_trans hc.2.2.2 hc.2.1)⟩⟩
    · simp

private lemma vol_box_ne_top :
    (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma integrable_jointPDF :
    Integrable (fun p : ℝ × ℝ => jointPDF35 p.1 p.2) (volume : Measure (ℝ × ℝ)) := by
  have hbox : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hbound_int : Integrable
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ × ℝ => (4 : ℝ)))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_indicator_iff hbox).2 (integrableOn_const vol_box_ne_top (by norm_num))
  refine Integrable.mono' hbound_int jointPDF35_meas.aestronglyMeasurable ?_
  filter_upwards with p
  exact jointPDF35_bound p

private lemma vol_box_prod_ne_top :
    ((volume : Measure ℝ).prod volume) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
  rw [Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma integrable_jointPDF_prod :
    Integrable (fun p : ℝ × ℝ => jointPDF35 p.1 p.2) ((volume : Measure ℝ).prod volume) := by
  have hbox : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hbound_int : Integrable
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ × ℝ => (4 : ℝ)))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff hbox).2 (integrableOn_const vol_box_prod_ne_top (by norm_num))
  refine Integrable.mono' hbound_int jointPDF35_meas.aestronglyMeasurable ?_
  filter_upwards with p
  exact jointPDF35_bound p

private lemma jointMeasure35_real_eq_integral {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    jointMeasure35.real s = ∫ p in s, jointPDF35 p.1 p.2 := by
  unfold jointMeasure35
  rw [withDensity_real_apply _ hs]
  have hfm : AEStronglyMeasurable (fun p : ℝ × ℝ => jointPDF35 p.1 p.2)
      (volume.restrict s) := jointPDF35_meas.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict s] (fun p : ℝ × ℝ => jointPDF35 p.1 p.2) :=
    ae_of_all _ (fun p => jointPDF35_nonneg p.1 p.2)
  exact (integral_eq_lintegral_of_nonneg_ae hnn hfm).symm

private lemma integral_fixed_x (x : ℝ) (hx : 0 < x ∧ x < 1) :
    (∫ y : ℝ, jointPDF35 x y ∂volume) = 3 * x ^ 2 := by
  have hfun : (fun y : ℝ => jointPDF35 x y) =
      (Set.Ioo (0 : ℝ) x).indicator (fun y : ℝ => 2 * (x + y)) := by
    funext y
    unfold jointPDF35
    split_ifs with hc
    · have hy : y ∈ Set.Ioo (0 : ℝ) x := ⟨hc.2.2.1, hc.2.2.2⟩
      rw [Set.indicator_of_mem hy]
    · have hy : y ∉ Set.Ioo (0 : ℝ) x := by
        intro hm
        exact hc ⟨hx.1, hx.2, hm.1, hm.2⟩
      rw [Set.indicator_of_notMem hy]
  rw [hfun, integral_indicator measurableSet_Ioo]
  have hconv : (∫ y in Set.Ioo (0 : ℝ) x, 2 * (x + y)) =
      ∫ y in (0 : ℝ)..x, 2 * (x + y) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le]
  rw [hconv]
  have hcongr : (∫ y in (0 : ℝ)..x, 2 * (x + y)) =
      ∫ y in (0 : ℝ)..x, ((2 * x) * y ^ 0 + 2 * y ^ 1) := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun y : ℝ => (2 * x) * y ^ 0)).intervalIntegrable 0 x)
    ((by fun_prop : Continuous (fun y : ℝ => 2 * y ^ 1)).intervalIntegrable 0 x)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := (0 : ℝ)) (b := x) 0,
    integral_pow (a := (0 : ℝ)) (b := x) 1]
  norm_num
  ring

private lemma integral_fixed_y (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    (∫ x : ℝ, jointPDF35 x y ∂volume) = 1 + 2 * y - 3 * y ^ 2 := by
  have hfun : (fun x : ℝ => jointPDF35 x y) =
      (Set.Ioo y 1).indicator (fun x : ℝ => 2 * (x + y)) := by
    funext x
    unfold jointPDF35
    split_ifs with hc
    · have hx : x ∈ Set.Ioo y 1 := ⟨hc.2.2.2, hc.2.1⟩
      rw [Set.indicator_of_mem hx]
    · have hx : x ∉ Set.Ioo y 1 := by
        intro hm
        exact hc ⟨lt_trans hy0 hm.1, hm.2, hy0, hm.1⟩
      rw [Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ioo]
  have hconv : (∫ x in Set.Ioo y 1, 2 * (x + y)) =
      ∫ x in y..1, 2 * (x + y) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy1.le]
  rw [hconv]
  have hcongr : (∫ x in y..1, 2 * (x + y)) =
      ∫ x in y..1, (2 * x ^ 1 + 2 * y) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => 2 * x ^ 1)).intervalIntegrable y 1)
    ((by fun_prop : Continuous (fun x : ℝ => 2 * y)).intervalIntegrable y 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := y) (b := (1 : ℝ)) 1]
  rw [intervalIntegral.integral_const]
  norm_num
  ring

private lemma jointPDF35_out_x (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) (y : ℝ) :
    jointPDF35 x y = 0 := by
  unfold jointPDF35
  have hnot : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
    rintro ⟨h0, h1, _, _⟩
    rcases hx with h | h <;> linarith
  simp [hnot]

private lemma jointPDF35_out_y (y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) (x : ℝ) :
    jointPDF35 x y = 0 := by
  unfold jointPDF35
  have hnot : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
    rintro ⟨_, hx1, hy0, hyx⟩
    rcases hy with h | h <;> linarith
  simp [hnot]

private lemma marginalX35_formula (x : ℝ) :
    marginalX35 x = if 0 < x ∧ x < 1 then 3 * x ^ 2 else 0 := by
  unfold marginalX35
  by_cases hx : 0 < x ∧ x < 1
  · rw [integral_fixed_x x hx]
    simp [hx]
  · have hzero : (fun y : ℝ => jointPDF35 x y) = fun _ => (0 : ℝ) := by
      funext y
      apply jointPDF35_out_x x _ y
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (not_lt.mp h)
      · exact Or.inr (not_lt.mp h)
    rw [hzero]
    simp [hx]

private lemma marginalY35_formula (y : ℝ) :
    marginalY35 y = if 0 < y ∧ y < 1 then 1 + 2 * y - 3 * y ^ 2 else 0 := by
  unfold marginalY35
  by_cases hy : 0 < y ∧ y < 1
  · rw [integral_fixed_y y hy.1 hy.2]
    simp [hy]
  · have hzero : (fun x : ℝ => jointPDF35 x y) = fun _ => (0 : ℝ) := by
      funext x
      apply jointPDF35_out_y y _ x
      rcases not_and_or.mp hy with h | h
      · exact Or.inl (not_lt.mp h)
      · exact Or.inr (not_lt.mp h)
    rw [hzero]
    simp [hy]

private lemma integral_A_x :
    (∫ x in Set.Ioo (0 : ℝ) (1 / 2), 3 * x ^ 2) = 1 / 8 := by
  have hconv : (∫ x in Set.Ioo (0 : ℝ) (1 / 2), 3 * x ^ 2) =
      ∫ x in (0 : ℝ)..(1 / 2), 3 * x ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hconv]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := (0 : ℝ)) (b := (1 / 2)) 2]
  norm_num

private lemma integral_B_y :
    (∫ y in Set.Ioo (1 / 2 : ℝ) 1, (1 + 2 * y - 3 * y ^ 2)) = 3 / 8 := by
  have hconv : (∫ y in Set.Ioo (1 / 2 : ℝ) 1, (1 + 2 * y - 3 * y ^ 2)) =
      ∫ y in (1 / 2 : ℝ)..1, (1 + 2 * y - 3 * y ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rw [hconv]
  have hcongr : (∫ y in (1 / 2 : ℝ)..1, (1 + 2 * y - 3 * y ^ 2)) =
      ∫ y in (1 / 2 : ℝ)..1, ((1 : ℝ) * y ^ 0 + 2 * y ^ 1 - 3 * y ^ 2) := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun y : ℝ => (1 : ℝ) * y ^ 0 + 2 * y ^ 1)).intervalIntegrable (1 / 2) 1)
    ((by fun_prop : Continuous (fun y : ℝ => 3 * y ^ 2)).intervalIntegrable (1 / 2) 1)]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun y : ℝ => (1 : ℝ) * y ^ 0)).intervalIntegrable (1 / 2) 1)
    ((by fun_prop : Continuous (fun y : ℝ => 2 * y ^ 1)).intervalIntegrable (1 / 2) 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) 0,
    integral_pow (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) 1,
    integral_pow (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) 2]
  norm_num

theorem p3_5_1 : p3_5_1_stmt := by
  intro y
  exact marginalY35_formula y

theorem p3_5_2 : p3_5_2_stmt := by
  refine ⟨marginalX35_formula, ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 4, ?_⟩
    rw [marginalX35_formula (1 / 2), marginalY35_formula (1 / 4)]
    norm_num [jointPDF35]
  · intro hInd
    let A : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
    let B : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
    have hAmeas : MeasurableSet A := measurableSet_Ioo
    have hBmeas : MeasurableSet B := measurableSet_Ioo
    have hInd_real : jointMeasure35.real (A ×ˢ B) =
        jointMeasure35.real (A ×ˢ Set.univ) * jointMeasure35.real (Set.univ ×ˢ B) := by
      have h := hInd.measure_inter_preimage_eq_mul A B hAmeas hBmeas
      have hpre1 : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by
        ext p
        simp
      have hpre2 : Prod.snd ⁻¹' B = (Set.univ : Set ℝ) ×ˢ B := by
        ext p
        simp
      have hinter : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by
        ext p
        simp
      rw [hinter, hpre1, hpre2] at h
      have h' := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_mul] at h'
      simpa [Measure.real] using h'
    have hAB : jointMeasure35.real (A ×ˢ B) = 0 := by
      rw [jointMeasure35_real_eq_integral (hAmeas.prod hBmeas)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro p hp
      unfold jointPDF35
      have hnot : ¬ (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1) := by
        rintro ⟨_, _, _, hlt⟩
        have hpA : p.1 < 1 / 2 := hp.1.2
        have hpB : 1 / 2 < p.2 := hp.2.1
        linarith
      simp [hnot]
    have hAval : jointMeasure35.real (A ×ˢ Set.univ) = 1 / 8 := by
      rw [jointMeasure35_real_eq_integral (hAmeas.prod MeasurableSet.univ)]
      rw [Measure.volume_eq_prod ℝ ℝ]
      have hint : IntegrableOn (fun p : ℝ × ℝ => jointPDF35 p.1 p.2)
          (A ×ˢ (Set.univ : Set ℝ)) ((volume : Measure ℝ).prod volume) :=
        integrable_jointPDF_prod.integrableOn
      rw [setIntegral_prod _ hint]
      simp_rw [Measure.restrict_univ]
      change ∫ x in A, marginalX35 x = 1 / 8
      have hcongr : (∫ x in A, marginalX35 x) =
          ∫ x in Set.Ioo (0 : ℝ) (1 / 2), 3 * x ^ 2 := by
        apply setIntegral_congr_fun hAmeas
        intro x hx
        have hxcond : 0 < x ∧ x < 1 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
        rw [marginalX35_formula x]
        simp [hxcond]
      rw [hcongr]
      exact integral_A_x
    have hBval : jointMeasure35.real (Set.univ ×ˢ B) = 3 / 8 := by
      rw [jointMeasure35_real_eq_integral (MeasurableSet.univ.prod hBmeas)]
      rw [Measure.volume_eq_prod ℝ ℝ]
      rw [← setIntegral_prod_swap (Set.univ : Set ℝ) B
        (fun p : ℝ × ℝ => jointPDF35 p.1 p.2)]
      have hintSwap : IntegrableOn (fun z : ℝ × ℝ => jointPDF35 z.swap.1 z.swap.2)
          (B ×ˢ (Set.univ : Set ℝ)) ((volume : Measure ℝ).prod volume) := by
        have h0 : IntegrableOn (fun p : ℝ × ℝ => jointPDF35 p.1 p.2)
            ((Set.univ : Set ℝ) ×ˢ B) ((volume : Measure ℝ).prod volume) :=
          integrable_jointPDF_prod.integrableOn
        simpa [Function.comp_def] using h0.swap
      rw [setIntegral_prod _ hintSwap]
      simp_rw [Measure.restrict_univ]
      change ∫ y in B, marginalY35 y = 3 / 8
      have hcongr : (∫ y in B, marginalY35 y) =
          ∫ y in Set.Ioo (1 / 2 : ℝ) 1, (1 + 2 * y - 3 * y ^ 2) := by
        apply setIntegral_congr_fun hBmeas
        intro y hy
        have hycond : 0 < y ∧ y < 1 := ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hy.1, hy.2⟩
        rw [marginalY35_formula y]
        simp [hycond]
      rw [hcongr]
      exact integral_B_y
    rw [hAB, hAval, hBval] at hInd_real
    norm_num at hInd_real

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_5
