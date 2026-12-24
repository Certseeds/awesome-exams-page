module

public import awesome_exams.ma212.final.y2020_spring.p3_1.statement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p3_1

public section

open MeasureTheory
open scoped ENNReal

private lemma laplaceDensity31_nonneg (x : ℝ) : 0 ≤ laplaceDensity31 x := by
  unfold laplaceDensity31
  positivity

private lemma imageDensity31_nonneg (x : ℝ) : 0 ≤ imageDensity31 x := by
  unfold imageDensity31
  split_ifs with hx
  · have hsq : 0 < Real.sqrt x := Real.sqrt_pos_of_pos hx
    positivity
  · exact le_rfl

private lemma laplaceDensity31_continuous : Continuous laplaceDensity31 := by
  unfold laplaceDensity31
  fun_prop

private lemma withDensity_apply_eq_ofReal {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {s : Set ℝ}
    (hs : MeasurableSet s) (hint : IntegrableOn g s volume) :
    (volume.withDensity (fun x => ENNReal.ofReal (g x))) s =
      ENNReal.ofReal (∫ x in s, g x ∂volume) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict s) hint
    (ae_of_all _ hg_nn)).symm


private lemma withDensity_real_eq_integral {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {s : Set ℝ}
    (hs : MeasurableSet s) (hint : IntegrableOn g s volume) :
    (volume.withDensity (fun x => ENNReal.ofReal (g x))).real s = ∫ x in s, g x ∂volume := by
  rw [Measure.real, withDensity_apply_eq_ofReal hg_nn hs hint]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => hg_nn x

private lemma integrable_laplaceDensity31 :
    Integrable laplaceDensity31 volume := by
  have hoi : IntegrableOn laplaceDensity31 (Set.Ioi (0 : ℝ)) volume := by
    have h := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)).integrable.const_mul (1 / 2 : ℝ)
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hx
    unfold laplaceDensity31
    rw [abs_of_pos hxpos]
    congr 2
    ring_nf
  have hic : IntegrableOn laplaceDensity31 (Set.Iic (0 : ℝ)) volume := by
    have h := (integrableOn_exp_mul_Iic (a := 1) (by norm_num : (0 : ℝ) < 1) (0 : ℝ)).integrable.const_mul (1 / 2 : ℝ)
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Iic
    intro x hx
    have hxle : x ≤ 0 := hx
    unfold laplaceDensity31
    rw [abs_of_nonpos hxle]
    congr 2
    ring_nf
  have hunion : IntegrableOn laplaceDensity31 (Set.Ioi (0 : ℝ) ∪ Set.Iic (0 : ℝ)) volume :=
    hoi.union hic
  rw [Set.Ioi_union_Iic] at hunion
  rwa [integrableOn_univ] at hunion

private lemma setIntegral_laplace_pos :
    (∫ x in Set.Ioi (0 : ℝ), laplaceDensity31 x ∂volume) = 1 / 2 := by
  have hEq : Set.EqOn laplaceDensity31
      (fun x : ℝ => (1 / 2) * Real.exp ((-1) * x)) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := hx
    unfold laplaceDensity31
    rw [abs_of_pos hxpos]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  rw [integral_const_mul]
  rw [integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)]
  norm_num

private lemma setIntegral_laplace_neg :
    (∫ x in Set.Iic (0 : ℝ), laplaceDensity31 x ∂volume) = 1 / 2 := by
  have hEq : Set.EqOn laplaceDensity31
      (fun x : ℝ => (1 / 2) * Real.exp (1 * x)) (Set.Iic (0 : ℝ)) := by
    intro x hx
    have hxle : x ≤ 0 := hx
    unfold laplaceDensity31
    rw [abs_of_nonpos hxle]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Iic hEq]
  rw [integral_const_mul]
  rw [integral_exp_mul_Iic (a := 1) (by norm_num : (0 : ℝ) < 1) (0 : ℝ)]
  norm_num

private lemma integral_laplaceDensity31 : ∫ x : ℝ, laplaceDensity31 x ∂volume = 1 := by
  have hf : Integrable laplaceDensity31 volume := integrable_laplaceDensity31
  have hadd := integral_add_compl (μ := volume) (f := laplaceDensity31) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by ext x; simp
  rw [hcompl] at hadd
  rw [setIntegral_laplace_pos, setIntegral_laplace_neg] at hadd
  linarith

private lemma laplaceMeasure31_prob : IsProbabilityMeasure laplaceMeasure31 := by
  constructor
  unfold laplaceMeasure31
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_laplaceDensity31
    (ae_of_all _ laplaceDensity31_nonneg)]
  rw [integral_laplaceDensity31]
  norm_num


private lemma integrableOn_imageDensity_Ioi :
    IntegrableOn imageDensity31 (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 / 2 : ℝ))
    (s := (-1 / 2 : ℝ)) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) *
      (x ^ (-1 / 2 : ℝ) * Real.exp (-(1 : ℝ) * x ^ (1 / 2 : ℝ))))
      (Set.Ioi (0 : ℝ)) volume :=
    h.integrable.const_mul (1 / 2 : ℝ)
  refine MeasureTheory.IntegrableOn.congr_fun h2 ?_ measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hx
  have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  dsimp only
  unfold imageDensity31
  rw [if_pos hxpos, hsqrt]
  have hneg : x ^ (-1 / 2 : ℝ) = (x ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hxpos.le]
  rw [hneg]
  have hxhalf : 0 < x ^ (1 / 2 : ℝ) := by positivity
  field_simp

private lemma integral_imageDensity_Ioo {y : ℝ} (hy : 0 < y) :
    ∫ z in Set.Ioo (0 : ℝ) y, imageDensity31 z ∂volume =
      1 - Real.exp (-Real.sqrt y) := by
  set r : ℝ := Real.sqrt y with hr_def
  have hrpos : 0 < r := Real.sqrt_pos_of_pos hy
  have hsq : r ^ 2 = y := Real.sq_sqrt hy.le
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) r,
      HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * u) (Set.Ioo (0 : ℝ) r) u := by
    intro u hu
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => u ^ 2) (Set.Ioo (0 : ℝ) r) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    have hfac : (a - b) * (a + b) = 0 := by nlinarith
    have hpos : a + b > 0 := by linarith
    have : a - b = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact h
      · linarith
    linarith
  have himage : (fun u : ℝ => u ^ 2) '' Set.Ioo (0 : ℝ) r = Set.Ioo (0 : ℝ) y := by
    rw [← hsq]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      constructor
      · exact sq_pos_of_pos hu.1
      · nlinarith [hu.1, hu.2, hrpos]
    · rintro ⟨hz0, hzr⟩
      refine ⟨Real.sqrt z, ⟨Real.sqrt_pos_of_pos hz0, ?_⟩, Real.sq_sqrt hz0.le⟩
      rw [Real.sqrt_lt hz0.le hrpos.le]
      exact hzr
  have hjac := integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) r) (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
    measurableSet_Ioo hderiv hinj imageDensity31
  rw [himage] at hjac
  rw [hjac]
  have hcongr : Set.EqOn (fun u : ℝ => |2 * u| • imageDensity31 (u ^ 2))
      (fun u : ℝ => Real.exp (-u)) (Set.Ioo (0 : ℝ) r) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hsqpos : 0 < u ^ 2 := sq_pos_of_pos hu0
    have hsqrt : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu0.le
    dsimp only
    unfold imageDensity31
    rw [if_pos hsqpos, hsqrt, smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * u)]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hconv : (∫ u in Set.Ioo (0 : ℝ) r, Real.exp (-u) ∂volume) =
      ∫ u in (0 : ℝ)..r, Real.exp (-u) := by
    calc
      (∫ u in Set.Ioo (0 : ℝ) r, Real.exp (-u) ∂volume)
          = ∫ u in Set.Ioc (0 : ℝ) r, Real.exp (-u) ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ u in (0 : ℝ)..r, Real.exp (-u) :=
        (intervalIntegral.integral_of_le hrpos.le).symm
  rw [hconv]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r)
    (f := fun x : ℝ => Real.exp x) (0 : ℝ)
  have hcalc : (∫ u in (0 : ℝ)..r, Real.exp (-u)) = ∫ u in (-r)..0, Real.exp u := by
    simpa using hsub
  rw [hcalc, integral_exp]
  simp

private lemma imageDensity31_eq_zero_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    imageDensity31 z = 0 := by
  unfold imageDensity31
  rw [if_neg (not_lt.mpr hz)]

private lemma integrableOn_imageDensity_Iic_nonpos {y : ℝ} (hy : y ≤ 0) :
    IntegrableOn imageDensity31 (Set.Iic y) volume := by
  have hsub : Set.Iic y ⊆ Set.Iic (0 : ℝ) := fun z hz => le_trans hz hy
  have hzero : Set.EqOn imageDensity31 (fun _ : ℝ => 0) (Set.Iic (0 : ℝ)) := by
    intro z hz
    exact imageDensity31_eq_zero_of_nonpos hz
  have hint0 : IntegrableOn imageDensity31 (Set.Iic (0 : ℝ)) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun (integrableOn_zero (s := Set.Iic (0 : ℝ))) ?_ measurableSet_Iic
    intro z hz
    exact (imageDensity31_eq_zero_of_nonpos hz).symm
  exact hint0.mono_set hsub

private lemma integral_imageDensity_Iic_nonpos {y : ℝ} (hy : y ≤ 0) :
    ∫ z in Set.Iic y, imageDensity31 z ∂volume = 0 := by
  have hzero : Set.EqOn imageDensity31 (fun _ : ℝ => 0) (Set.Iic y) := by
    intro z hz
    exact imageDensity31_eq_zero_of_nonpos (le_trans hz hy)
  rw [setIntegral_congr_fun measurableSet_Iic hzero]
  simp

private lemma integral_imageDensity_Iic_pos {y : ℝ} (hy : 0 < y) :
    ∫ z in Set.Iic y, imageDensity31 z ∂volume =
      1 - Real.exp (-Real.sqrt y) := by
  have hset : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y :=
    (Set.Iic_union_Ioc_eq_Iic hy.le).symm
  have hzero : Set.EqOn imageDensity31 (fun _ : ℝ => 0) (Set.Iic (0 : ℝ)) := by
    intro z hz
    exact imageDensity31_eq_zero_of_nonpos hz
  have hzero_int : (∫ z in Set.Iic (0 : ℝ), imageDensity31 z ∂volume) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic hzero]
    simp
  have hint0 : IntegrableOn imageDensity31 (Set.Iic (0 : ℝ)) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun (integrableOn_zero (s := Set.Iic (0 : ℝ))) ?_ measurableSet_Iic
    intro z hz
    exact (imageDensity31_eq_zero_of_nonpos hz).symm
  have hintpos : IntegrableOn imageDensity31 (Set.Ioc (0 : ℝ) y) volume :=
    integrableOn_imageDensity_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) y) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_Iic] at hz1
    simp only [Set.mem_Ioc] at hz2
    linarith [hz1, hz2.1]
  have hunion := MeasureTheory.setIntegral_union (f := imageDensity31)
    (μ := volume) (s := Set.Iic (0 : ℝ)) (t := Set.Ioc (0 : ℝ) y)
    hdisj measurableSet_Ioc hint0 hintpos
  rw [hset, hunion, hzero_int, zero_add]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_imageDensity_Ioo hy

private lemma laplace_preimage_subset_singleton {y : ℝ} (hy : y ≤ 0) :
    (fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y ⊆ ({0} : Set ℝ) := by
  intro x hx
  simp only [Set.mem_preimage, Set.mem_Iic] at hx
  simp only [Set.mem_singleton_iff]
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hzero : x ^ 2 = 0 := le_antisymm (le_trans hx hy) hnonneg
  exact sq_eq_zero_iff.mp hzero

private lemma laplace_preimage_Iic_pos {y : ℝ} (hy : 0 < y) :
    (fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y =
      Set.Icc (-Real.sqrt y) (Real.sqrt y) := by
  have hrpos : 0 < Real.sqrt y := Real.sqrt_pos_of_pos hy
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
  constructor
  · intro h
    have h' : |x| ≤ Real.sqrt y := by
      rw [← abs_of_pos hrpos, ← sq_le_sq, hsq]
      exact h
    exact abs_le.mp h'
  · intro h
    have h' : |x| ≤ Real.sqrt y := by
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    rw [← hsq]
    exact (sq_le_sq).mpr (by simpa [abs_of_pos hrpos] using h')

private lemma setIntegral_laplace_Icc {r : ℝ} (hr : 0 < r) :
    (∫ x in Set.Icc (-r) r, laplaceDensity31 x ∂volume) =
      1 - Real.exp (-r) := by
  have hIcc : (∫ x in Set.Icc (-r) r, laplaceDensity31 x ∂volume) =
      ∫ x in (-r)..r, laplaceDensity31 x := by
    calc
      (∫ x in Set.Icc (-r) r, laplaceDensity31 x ∂volume)
          = ∫ x in Set.Ioo (-r) r, laplaceDensity31 x ∂volume :=
        MeasureTheory.integral_Icc_eq_integral_Ioo
      _ = ∫ x in Set.Ioc (-r) r, laplaceDensity31 x ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (-r)..r, laplaceDensity31 x :=
        (intervalIntegral.integral_of_le (by linarith : (-r) ≤ r)).symm
  rw [hIcc]
  have hint1 : IntervalIntegrable laplaceDensity31 volume (-r) 0 :=
    laplaceDensity31_continuous.intervalIntegrable (-r) 0
  have hint2 : IntervalIntegrable laplaceDensity31 volume 0 r :=
    laplaceDensity31_continuous.intervalIntegrable 0 r
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hadd]
  have hneg : (∫ x in (-r)..0, laplaceDensity31 x ∂volume) = 1 / 2 * (1 - Real.exp (-r)) := by
    have hEq : Set.EqOn laplaceDensity31 (fun x : ℝ => (1 / 2) * Real.exp x)
        (Set.uIcc (-r) 0) := by
      intro x hx
      have hxle : x ≤ 0 := by
        have := Set.mem_uIcc.mp hx
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      unfold laplaceDensity31
      rw [abs_of_nonpos hxle]
      congr 2
      ring
    rw [intervalIntegral.integral_congr hEq]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_exp]
    rw [Real.exp_zero]
  have hpos : (∫ x in (0 : ℝ)..r, laplaceDensity31 x ∂volume) = 1 / 2 * (1 - Real.exp (-r)) := by
    have hEq : Set.EqOn laplaceDensity31 (fun x : ℝ => (1 / 2) * Real.exp (-x))
        (Set.uIcc 0 r) := by
      intro x hx
      have hxge : 0 ≤ x := by
        have := Set.mem_uIcc.mp hx
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      unfold laplaceDensity31
      rw [abs_of_nonneg hxge]
    rw [intervalIntegral.integral_congr hEq]
    rw [intervalIntegral.integral_const_mul]
    have hcalc : (∫ x in (0 : ℝ)..r, Real.exp (-x)) = ∫ x in (-r)..0, Real.exp x := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r)
        (f := fun x : ℝ => Real.exp x) (0 : ℝ)
      simpa using h
    rw [hcalc, integral_exp]
    simp
  rw [hneg, hpos]
  ring

private lemma laplace_map_real_Iic {y : ℝ} (hy : 0 < y) :
    (laplaceMeasure31.map (fun x : ℝ => x ^ 2)).real (Set.Iic y) =
      1 - Real.exp (-Real.sqrt y) := by
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [map_measureReal_apply hmeas_sq measurableSet_Iic]
  unfold laplaceMeasure31
  have hIntOn : IntegrableOn laplaceDensity31
      ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y) volume :=
    integrable_laplaceDensity31.integrableOn
  rw [withDensity_real_eq_integral laplaceDensity31_nonneg
    (measurableSet_Iic.preimage hmeas_sq) hIntOn]
  rw [laplace_preimage_Iic_pos hy]
  rw [setIntegral_laplace_Icc (Real.sqrt_pos_of_pos hy)]

private lemma laplace_map_real_Iic_nonpos {y : ℝ} (hy : y ≤ 0) :
    (laplaceMeasure31.map (fun x : ℝ => x ^ 2)).real (Set.Iic y) = 0 := by
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [map_measureReal_apply hmeas_sq measurableSet_Iic]
  unfold laplaceMeasure31
  have hpre : ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y) ⊆ ({0} : Set ℝ) :=
    laplace_preimage_subset_singleton hy
  have hvolzero : volume ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y) = 0 := by
    apply measure_mono_null hpre
    simp
  have hIntOn : IntegrableOn laplaceDensity31
      ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y) volume :=
    integrable_laplaceDensity31.integrableOn
  rw [withDensity_real_eq_integral laplaceDensity31_nonneg
    (measurableSet_Iic.preimage hmeas_sq) hIntOn]
  have hrestrict : volume.restrict ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y) = 0 :=
    Measure.restrict_eq_zero.mpr hvolzero
  change (∫ x : ℝ, laplaceDensity31 x ∂(volume.restrict
    ((fun x : ℝ => x ^ 2) ⁻¹' Set.Iic y))) = 0
  rw [hrestrict, integral_zero_measure]

private lemma imageMeasure31_real_Iic {y : ℝ} (hy : 0 < y) :
    imageMeasure31.real (Set.Iic y) = 1 - Real.exp (-Real.sqrt y) := by
  unfold imageMeasure31
  have hIntOn : IntegrableOn imageDensity31 (Set.Iic y) volume := by
    have hset : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y :=
      (Set.Iic_union_Ioc_eq_Iic hy.le).symm
    rw [hset]
    have hzero : Set.EqOn imageDensity31 (fun _ : ℝ => 0) (Set.Iic (0 : ℝ)) := by
      intro z hz
      exact imageDensity31_eq_zero_of_nonpos hz
    have hint0 : IntegrableOn imageDensity31 (Set.Iic (0 : ℝ)) volume := by
      refine MeasureTheory.IntegrableOn.congr_fun (integrableOn_zero (s := Set.Iic (0 : ℝ))) ?_ measurableSet_Iic
      intro z hz
      exact (imageDensity31_eq_zero_of_nonpos hz).symm
    have hintpos : IntegrableOn imageDensity31 (Set.Ioc (0 : ℝ) y) volume :=
      integrableOn_imageDensity_Ioi.mono_set Set.Ioc_subset_Ioi_self
    exact hint0.union hintpos
  rw [withDensity_real_eq_integral imageDensity31_nonneg measurableSet_Iic hIntOn]
  exact integral_imageDensity_Iic_pos hy

private lemma imageMeasure31_real_Iic_nonpos {y : ℝ} (hy : y ≤ 0) :
    imageMeasure31.real (Set.Iic y) = 0 := by
  unfold imageMeasure31
  have hIntOn : IntegrableOn imageDensity31 (Set.Iic y) volume :=
    integrableOn_imageDensity_Iic_nonpos hy
  rw [withDensity_real_eq_integral imageDensity31_nonneg measurableSet_Iic hIntOn]
  exact integral_imageDensity_Iic_nonpos hy

private lemma integrableOn_imageDensity_Iic_pos {y : ℝ} (hy : 0 < y) :
    IntegrableOn imageDensity31 (Set.Iic y) volume := by
  have hset : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y :=
    (Set.Iic_union_Ioc_eq_Iic hy.le).symm
  rw [hset]
  have hint0 : IntegrableOn imageDensity31 (Set.Iic (0 : ℝ)) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun (integrableOn_zero (s := Set.Iic (0 : ℝ))) ?_ measurableSet_Iic
    intro z hz
    exact (imageDensity31_eq_zero_of_nonpos hz).symm
  have hintpos : IntegrableOn imageDensity31 (Set.Ioc (0 : ℝ) y) volume :=
    integrableOn_imageDensity_Ioi.mono_set Set.Ioc_subset_Ioi_self
  exact hint0.union hintpos

private lemma imageMeasure31_apply_Iic_eq_ofReal {y : ℝ}
    (hIntOn : IntegrableOn imageDensity31 (Set.Iic y) volume) :
    imageMeasure31 (Set.Iic y) = ENNReal.ofReal (imageMeasure31.real (Set.Iic y)) := by
  unfold imageMeasure31
  rw [withDensity_apply_eq_ofReal imageDensity31_nonneg measurableSet_Iic hIntOn]
  rw [withDensity_real_eq_integral imageDensity31_nonneg measurableSet_Iic hIntOn]

private lemma map_square_eq_image : laplaceMeasure31.map (fun x : ℝ => x ^ 2) = imageMeasure31 := by
  haveI : IsProbabilityMeasure laplaceMeasure31 := laplaceMeasure31_prob
  refine Measure.ext_of_Iic _ _ (fun y => ?_)
  by_cases hy : 0 < y
  · have hreal1 := laplace_map_real_Iic hy
    have hreal2 := imageMeasure31_real_Iic hy
    have hfun1 : (laplaceMeasure31.map (fun x : ℝ => x ^ 2)) (Set.Iic y) ≠ ⊤ :=
      measure_ne_top _ _
    have hIntOn : IntegrableOn imageDensity31 (Set.Iic y) volume :=
      integrableOn_imageDensity_Iic_pos hy
    calc
      (laplaceMeasure31.map (fun x : ℝ => x ^ 2)) (Set.Iic y)
          = ENNReal.ofReal ((laplaceMeasure31.map (fun x : ℝ => x ^ 2)).real (Set.Iic y)) :=
        (ofReal_measureReal hfun1).symm
      _ = ENNReal.ofReal (imageMeasure31.real (Set.Iic y)) := by rw [hreal1, hreal2]
      _ = imageMeasure31 (Set.Iic y) :=
        (imageMeasure31_apply_Iic_eq_ofReal hIntOn).symm
  · have hle : y ≤ 0 := le_of_not_gt hy
    have hreal1 := laplace_map_real_Iic_nonpos hle
    have hreal2 := imageMeasure31_real_Iic_nonpos hle
    have hfun1 : (laplaceMeasure31.map (fun x : ℝ => x ^ 2)) (Set.Iic y) ≠ ⊤ :=
      measure_ne_top _ _
    have hIntOn : IntegrableOn imageDensity31 (Set.Iic y) volume :=
      integrableOn_imageDensity_Iic_nonpos hle
    calc
      (laplaceMeasure31.map (fun x : ℝ => x ^ 2)) (Set.Iic y)
          = ENNReal.ofReal ((laplaceMeasure31.map (fun x : ℝ => x ^ 2)).real (Set.Iic y)) :=
        (ofReal_measureReal hfun1).symm
      _ = ENNReal.ofReal (imageMeasure31.real (Set.Iic y)) := by rw [hreal1, hreal2]
      _ = imageMeasure31 (Set.Iic y) :=
        (imageMeasure31_apply_Iic_eq_ofReal hIntOn).symm

theorem p3_1 : p3_1_stmt := by
  refine ⟨laplaceMeasure31_prob, ?_, map_square_eq_image⟩
  haveI : IsProbabilityMeasure laplaceMeasure31 := laplaceMeasure31_prob
  rw [← map_square_eq_image]
  infer_instance

end

end awesome_exams.ma212.final.y2020_spring.p3_1
