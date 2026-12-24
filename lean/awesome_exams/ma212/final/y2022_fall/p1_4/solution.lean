module

public import awesome_exams.ma212.final.y2022_fall.p1_4.statement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_4

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

public section

private lemma gammaPDF_eq_two_mul {y : ℝ} (hy : 0 < y) :
    gammaPDF (1 / 2) (1 / 2) y =
      (2 : ℝ≥0∞) * (ENNReal.ofReal (|1 / (2 * Real.sqrt y)|) *
        gaussianPDF 0 1 (Real.sqrt y)) := by
  rw [gammaPDF_of_nonneg hy.le]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity :
    (0 : ℝ) ≤ |1 / (2 * Real.sqrt y)|)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  unfold gaussianPDFReal
  have hy0 : 0 ≤ y := le_of_lt hy
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos_of_pos hy
  have hsqrt_sq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt y))]
  rw [Real.Gamma_one_half_eq]
  have hconst : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_div' (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]
  rw [hconst]
  simp only [NNReal.coe_one, mul_one]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  rw [hsqrt2pi]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpow : y ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt y)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_neg hy0, ← Real.sqrt_eq_rpow]
  rw [hpow]
  rw [show ((Real.sqrt y - 0) ^ 2) = y by simpa using hsqrt_sq]
  have harg : -(1 / 2 * y) = -y / 2 := by ring
  rw [harg]
  field_simp [hpi_pos.ne', h2_pos.ne', hsqrt_pos.ne']

private lemma gaussianPDF_even (x : ℝ) :
    gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  unfold gaussianPDF gaussianPDFReal
  congr 1
  have hsq : (-x - 0) ^ 2 = (x - 0) ^ 2 := by ring
  rw [hsq]

private lemma gammaHalfPDF_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    gammaPDF (1 / 2) (1 / 2) y = 0 := by
  rcases hy.lt_or_eq with hlt | rfl
  · exact gammaPDF_of_neg hlt
  · have he : (1 / 2 : ℝ) - 1 ≠ 0 := by norm_num
    unfold gammaPDF gammaPDFReal
    rw [ite_eq_left le_rfl, Real.zero_rpow he]
    simp

private lemma gaussian_map_square_apply (S : Set ℝ) (hS : MeasurableSet S) :
    ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2)) S =
      gammaMeasure (1 / 2) (1 / 2) S := by
  let f : ℝ → ℝ := fun x => x ^ 2
  have hfmeas : Measurable f := by fun_prop
  let Apos : Set ℝ := f ⁻¹' S ∩ Set.Ioi (0 : ℝ)
  let Aneg : Set ℝ := f ⁻¹' S ∩ Set.Iio (0 : ℝ)
  let A0 : Set ℝ := f ⁻¹' S ∩ {0}
  let Ppos : Set ℝ := S ∩ Set.Ioi (0 : ℝ)
  have hpre_meas : MeasurableSet (f ⁻¹' S) := hfmeas hS
  have hApos_meas : MeasurableSet Apos := hpre_meas.inter measurableSet_Ioi
  have hAneg_meas : MeasurableSet Aneg := hpre_meas.inter measurableSet_Iio
  have hA0_meas : MeasurableSet A0 := hpre_meas.inter (measurableSet_singleton 0)
  have hPpos_meas : MeasurableSet Ppos := hS.inter measurableSet_Ioi
  let A : ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal |1 / (2 * Real.sqrt y)| * gaussianPDF 0 1 (Real.sqrt y)
  have hinj_sqrt : Set.InjOn Real.sqrt Ppos := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := le_of_lt hx.2
    have hy0 : 0 ≤ y := le_of_lt hy.2
    exact (Real.sqrt_inj hx0 hy0).mp hxy
  have himage_sqrt : Real.sqrt '' Ppos = Apos := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyS, hypos⟩, rfl⟩
      refine ⟨?_, Real.sqrt_pos_of_pos hypos⟩
      change (Real.sqrt y) ^ 2 ∈ S
      rw [Real.sq_sqrt (le_of_lt hypos)]
      exact hyS
    · rintro ⟨hxpre, hxpos⟩
      refine ⟨x ^ 2, ?_, ?_⟩
      · exact ⟨hxpre, sq_pos_of_pos hxpos⟩
      · exact Real.sqrt_sq (le_of_lt hxpos)
  have hpos_int : ∫⁻ x in Apos, gaussianPDF 0 1 x ∂volume = ∫⁻ y in Ppos, A y := by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (s := Ppos) (f := Real.sqrt) (f' := fun y => 1 / (2 * Real.sqrt y))
      hPpos_meas
      (by
        intro y hy
        exact (Real.hasDerivAt_sqrt (ne_of_gt hy.2)).hasDerivWithinAt)
      hinj_sqrt (gaussianPDF 0 1)
    rw [himage_sqrt] at h
    exact h
  have hinj_neg : Set.InjOn (fun x : ℝ => -x) Apos := by
    intro x _ y _ hxy
    linarith
  have himage_neg : (fun x : ℝ => -x) '' Apos = Aneg := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hypos : 0 < y := hy.2
      refine ⟨?_, ?_⟩
      · change (-y) ^ 2 ∈ S
        have hsq : (-y) ^ 2 = y ^ 2 := by ring
        rw [hsq]
        exact hy.1
      · change -y < 0
        linarith
    · rintro ⟨hxpre, hxneg⟩
      have hxneg' : x < 0 := hxneg
      refine ⟨-x, ?_, by ring⟩
      refine ⟨?_, ?_⟩
      · change (-x) ^ 2 ∈ S
        have hsq : (-x) ^ 2 = x ^ 2 := by ring
        rw [hsq]
        exact hxpre
      · change 0 < -x
        linarith
  have hneg_int : ∫⁻ x in Aneg, gaussianPDF 0 1 x ∂volume =
      ∫⁻ x in Apos, gaussianPDF 0 1 x ∂volume := by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (s := Apos) (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ))
      hApos_meas
      (by
        intro x _
        exact ((hasDerivAt_id x).neg).hasDerivWithinAt)
      hinj_neg (gaussianPDF 0 1)
    rw [himage_neg] at h
    have hfun : (fun y : ℝ => ENNReal.ofReal |-1| *
        gaussianPDF 0 1 ((fun x : ℝ => -x) y)) =
        (fun y : ℝ => gaussianPDF 0 1 y) := by
      funext y
      simp [gaussianPDF_even]
    rw [hfun] at h
    exact h
  have hpre_eq : f ⁻¹' S = (Apos ∪ Aneg) ∪ A0 := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hxlt | hxeq | hxgt
      · exact Or.inl (Or.inr ⟨hx, hxlt⟩)
      · exact Or.inr ⟨hx, hxeq⟩
      · exact Or.inl (Or.inl ⟨hx, hxgt⟩)
    · intro hx
      rcases hx with (hpos | hneg) | hzero
      · exact hpos.1
      · exact hneg.1
      · exact hzero.1
  have hdisj_pos_neg : Disjoint Apos Aneg := by
    rw [Set.disjoint_left]
    intro x hxpos hxneg
    have hxpos' : 0 < x := hxpos.2
    have hxneg' : x < 0 := hxneg.2
    linarith
  have hdisj_union_zero : Disjoint (Apos ∪ Aneg) A0 := by
    rw [Set.disjoint_left]
    intro x hx hx0
    have hx0' : x = 0 := hx0.2
    rcases hx with hxpos | hxneg
    · have hxpos' : 0 < x := hxpos.2
      linarith
    · have hxneg' : x < 0 := hxneg.2
      linarith
  have hsplit : ∫⁻ x in f ⁻¹' S, gaussianPDF 0 1 x ∂volume =
      (∫⁻ x in Apos, gaussianPDF 0 1 x ∂volume) +
        ∫⁻ x in Aneg, gaussianPDF 0 1 x ∂volume := by
    rw [hpre_eq,
      MeasureTheory.lintegral_union hA0_meas hdisj_union_zero,
      MeasureTheory.lintegral_union hAneg_meas hdisj_pos_neg]
    have hzero_int : ∫⁻ x in A0, gaussianPDF 0 1 x ∂volume = 0 := by
      apply MeasureTheory.setLIntegral_measure_zero
      have hsub : A0 ⊆ {0} := Set.inter_subset_right
      exact measure_mono_null hsub Real.volume_singleton
    rw [hzero_int, add_zero]
  have hgamma_pos : ∫⁻ y in Ppos, gammaPDF (1 / 2) (1 / 2) y =
      (2 : ℝ≥0∞) * ∫⁻ y in Ppos, A y := by
    calc ∫⁻ y in Ppos, gammaPDF (1 / 2) (1 / 2) y
        = ∫⁻ y, (Ppos.indicator (fun y => gammaPDF (1 / 2) (1 / 2) y)) y :=
          (MeasureTheory.lintegral_indicator hPpos_meas _).symm
      _ = ∫⁻ y, (2 : ℝ≥0∞) * (Ppos.indicator A) y := by
          apply MeasureTheory.lintegral_congr
          intro y
          by_cases hy : y ∈ Ppos
          · simp only [Set.indicator_of_mem hy]
            exact gammaPDF_eq_two_mul hy.2
          · simp [Set.indicator_of_notMem hy]
      _ = (2 : ℝ≥0∞) * ∫⁻ y, (Ppos.indicator A) y := by
          rw [MeasureTheory.lintegral_const_mul' (2 : ℝ≥0∞) _
            (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      _ = (2 : ℝ≥0∞) * ∫⁻ y in Ppos, A y := by
          rw [MeasureTheory.lintegral_indicator hPpos_meas]
  have hgamma_S : gammaMeasure (1 / 2) (1 / 2) S = ∫⁻ y in Ppos,
      gammaPDF (1 / 2) (1 / 2) y := by
    rw [gammaMeasure, MeasureTheory.withDensity_apply' _ S]
    have hstep : Set.EqOn (fun y => gammaPDF (1 / 2) (1 / 2) y)
        ((Set.Ioi (0 : ℝ)).indicator (fun y => gammaPDF (1 / 2) (1 / 2) y)) S := by
      intro y hy
      by_cases hpos : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hpos]
      · have hle : y ≤ 0 := le_of_not_gt hpos
        rw [Set.indicator_of_notMem hpos]
        exact gammaHalfPDF_of_nonpos hle
    rw [MeasureTheory.setLIntegral_congr_fun hS hstep,
      MeasureTheory.setLIntegral_indicator measurableSet_Ioi
        (fun y => gammaPDF (1 / 2) (1 / 2) y)]
    rw [Set.inter_comm]
  calc ((gaussianReal 0 1).map f) S
      = gaussianReal 0 1 (f ⁻¹' S) := by
        rw [Measure.map_apply hfmeas hS]
    _ = ∫⁻ x in f ⁻¹' S, gaussianPDF 0 1 x := by
        rw [gaussianReal_apply 0 (v := (1 : ℝ≥0))
          (by norm_num : (1 : ℝ≥0) ≠ 0) (f ⁻¹' S)]
    _ = (∫⁻ x in Apos, gaussianPDF 0 1 x ∂volume) +
          ∫⁻ x in Aneg, gaussianPDF 0 1 x ∂volume := hsplit
    _ = (∫⁻ y in Ppos, A y) + ∫⁻ y in Ppos, A y := by
        have hnegP : ∫⁻ x in Aneg, gaussianPDF 0 1 x ∂volume =
            ∫⁻ y in Ppos, A y := hneg_int.trans hpos_int
        exact congrArg₂ (fun u v : ℝ≥0∞ => u + v) hpos_int hnegP
    _ = (2 : ℝ≥0∞) * ∫⁻ y in Ppos, A y := by
        rw [two_mul]
    _ = ∫⁻ y in Ppos, gammaPDF (1 / 2) (1 / 2) y := hgamma_pos.symm
    _ = gammaMeasure (1 / 2) (1 / 2) S := hgamma_S.symm

private lemma map_square_gaussian :
    (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) =
      gammaMeasure (1 / 2) (1 / 2) := by
  apply Measure.ext
  intro S hS
  exact gaussian_map_square_apply S hS

private lemma optionD_holds : optionD := by
  intro Ω _ μ _ X Y hXmeas hYmeas hXlaw hYlaw
  constructor
  · calc μ.map (fun ω : Ω => (X ω) ^ 2)
        = (μ.map X).map (fun x : ℝ => x ^ 2) := by
          rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ => x ^ 2) hXmeas]
          rfl
      _ = (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) := by rw [hXlaw]
      _ = gammaMeasure (1 / 2) (1 / 2) := map_square_gaussian
      _ = chiSquare 1 := by
          unfold chiSquare
          norm_num
  · calc μ.map (fun ω : Ω => (Y ω) ^ 2)
        = (μ.map Y).map (fun x : ℝ => x ^ 2) := by
          rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ => x ^ 2) hYmeas]
          rfl
      _ = (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) := by rw [hYlaw]
      _ = gammaMeasure (1 / 2) (1 / 2) := map_square_gaussian
      _ = chiSquare 1 := by
          unfold chiSquare
          norm_num

private lemma not_optionA : ¬ optionA := by
  intro hA
  have h := hA ℝ (gaussianReal 0 1) id id measurable_id measurable_id
    Measure.map_id Measure.map_id
  have htwo : (fun x : ℝ => id x + id x) = fun x : ℝ => (2 : ℝ) * x := by
    funext x
    simp [two_mul]
  rw [htwo, gaussianReal_map_const_mul] at h
  have hvar := congrArg (fun ν : Measure ℝ => Var[id; ν]) h
  simp only [variance_id_gaussianReal] at hvar
  norm_num at hvar

private lemma integral_exp_neg_two_sq_gaussian :
    ∫ x : ℝ, Real.exp (-(x ^ 2 + x ^ 2)) ∂(gaussianReal 0 1) = (Real.sqrt 5)⁻¹ := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)]
  · have hfn : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (-(x ^ 2 + x ^ 2))) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(5 / 2 : ℝ) * x ^ 2) := by
      funext x
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
        gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfn, integral_const_mul, integral_gaussian (5 / 2 : ℝ)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    have hsqrt_div : Real.sqrt (Real.pi / (5 / 2 : ℝ)) =
        Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt 5 := by
      rw [show Real.pi / (5 / 2 : ℝ) = (2 * Real.pi) / 5 by ring,
        Real.sqrt_div (by positivity), hsqrt2pi]
    rw [hsqrt2pi, hsqrt_div]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi' : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2, hpi', h5]
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma integral_exp_neg_chiSquare2 :
    ∫ y : ℝ, Real.exp (-y) ∂(chiSquare 2) = 1 / 3 := by
  have hchi : chiSquare 2 = gammaMeasure 1 (1 / 2) := by
    unfold chiSquare
    norm_num
  rw [hchi, gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (by unfold gammaPDF; fun_prop)]
  · have hfn : (fun y : ℝ => (gammaPDF 1 (1 / 2) y).toReal • Real.exp (-y)) =
        (Set.Ici (0 : ℝ)).indicator
          (fun y : ℝ => (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * y)) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [Set.indicator_of_mem hy, gammaPDF, ENNReal.toReal_ofReal
          (gammaPDFReal_nonneg (by norm_num) (by norm_num) y), smul_eq_mul]
        unfold gammaPDFReal
        rw [ite_eq_left hy]
        simp only [Real.Gamma_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · rw [Set.indicator_of_notMem hy, gammaPDF_of_neg (not_le.mp hy)]
        simp
    rw [hfn, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul]
    have hexp : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(3 / 2 : ℝ) * y) = (3 / 2 : ℝ)⁻¹ := by
      have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ => -(2 / 3 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t))
            (Real.exp (-(3 / 2 : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -(3 / 2 : ℝ) * t) (-(3 / 2 : ℝ)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(3 / 2 : ℝ))
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(3 / 2 : ℝ) * t))
            (Real.exp (-(3 / 2 : ℝ) * x) * -(3 / 2 : ℝ)) x :=
          (Real.hasDerivAt_exp (-(3 / 2 : ℝ) * x)).comp x h1
        have h3 := h2.const_mul (-(2 / 3 : ℝ))
        have hval : -(2 / 3 : ℝ) * (Real.exp (-(3 / 2 : ℝ) * x) * -(3 / 2 : ℝ)) =
            Real.exp (-(3 / 2 : ℝ) * x) := by ring
        rwa [hval] at h3
      have htend : Filter.Tendsto (fun t : ℝ => -(2 / 3 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t))
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun t : ℝ => -(3 / 2 : ℝ) * t)
            Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
        have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(3 / 2 : ℝ) * t))
            Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
        simpa using hexp0.const_mul (-(2 / 3 : ℝ))
      have hint : IntegrableOn (fun y : ℝ => Real.exp (-(3 / 2 : ℝ) * y))
          (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) 0
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
      norm_num
    rw [hexp]
    norm_num
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma not_optionB : ¬ optionB := by
  intro hB
  have h := hB ℝ (gaussianReal 0 1) id id measurable_id measurable_id
    Measure.map_id Measure.map_id
  have hint := congrArg (fun ν : Measure ℝ => ∫ y : ℝ, Real.exp (-y) ∂ν) h
  rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)] at hint
  simp only [id_eq] at hint
  rw [integral_exp_neg_two_sq_gaussian, integral_exp_neg_chiSquare2] at hint
  have hsq : ((Real.sqrt 5)⁻¹) ^ 2 = (1 / 3 : ℝ) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hint
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

private lemma not_optionC : ¬ optionC := by
  intro hC
  have h := hC ℝ (gaussianReal 0 1) id id measurable_id measurable_id
    Measure.map_id Measure.map_id
  have h1 := congrArg (fun ν : Measure ℝ => ν ({1} : Set ℝ)) h
  have hmeas : Measurable (fun x : ℝ => (id x) ^ 2 / (id x) ^ 2) := by fun_prop
  rw [Measure.map_apply hmeas (measurableSet_singleton 1)] at h1
  have hrhs : fisherF 1 1 ({1} : Set ℝ) = 0 := by
    rw [fisherF, withDensity_apply _ (measurableSet_singleton 1)]
    have hzero : (volume : Measure ℝ).restrict ({1} : Set ℝ) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact Real.volume_singleton
    change (∫⁻ x, ENNReal.ofReal (fisherFPDF 1 1 x)
      ∂((volume : Measure ℝ).restrict ({1} : Set ℝ))) = 0
    rw [hzero, lintegral_zero_measure]
  rw [hrhs] at h1
  have hsub :
      ({0} : Set ℝ)ᶜ ⊆ (fun x : ℝ => (id x) ^ 2 / (id x) ^ 2) ⁻¹' ({1} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, id_eq]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    exact div_self hx2
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hcompl : (gaussianReal 0 1) ({0} : Set ℝ)ᶜ = 1 := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, measure_singleton, tsub_zero]
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = (gaussianReal 0 1) ({0} : Set ℝ)ᶜ := hcompl.symm
      _ ≤ (gaussianReal 0 1) ((fun x : ℝ => (id x) ^ 2 / (id x) ^ 2) ⁻¹' ({1} : Set ℝ)) :=
        measure_mono hsub
      _ = 0 := h1
  exact absurd hle (by simp)

theorem p1_4 : p1_4_stmt :=
  ⟨optionD_holds, not_optionA, not_optionB, not_optionC⟩

end

end awesome_exams.ma212.final.y2022_fall.p1_4
