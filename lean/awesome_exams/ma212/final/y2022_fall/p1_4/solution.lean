module

public import awesome_exams.ma212.final.y2022_fall.p1_4.statement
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

theorem p1_4 : p1_4_stmt := by
  intro Ω _ μ _ X Y hXmeas hYmeas hXlaw hYlaw
  have hX2meas : Measurable (fun ω : Ω => (X ω) ^ 2) := hXmeas.pow_const 2
  have hY2meas : Measurable (fun ω : Ω => (Y ω) ^ 2) := hYmeas.pow_const 2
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

end

end awesome_exams.ma212.final.y2022_fall.p1_4
