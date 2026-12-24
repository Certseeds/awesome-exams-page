module

public import awesome_exams.ma212.final.y2022_spring.p2_9.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.show false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2022_spring.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory

public section

-- Private helper lemmas for the proof of p2_9.


private lemma lintegral_comp_mul_mul_of_measurable (k : ℝ) (hk : 0 < k)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t : ℝ, f (k * t) * ENNReal.ofReal k = ∫⁻ u : ℝ, f u := by
  have hmap : Measure.map (fun t : ℝ => k * t) (volume : Measure ℝ) =
      ENNReal.ofReal k⁻¹ • (volume : Measure ℝ) := by
    rw [Real.map_volume_mul_left (ne_of_gt hk), abs_of_pos (inv_pos.mpr hk)]
  have h := lintegral_map (μ := (volume : Measure ℝ)) (f := f) (g := fun t : ℝ => k * t)
    hf (by fun_prop)
  rw [hmap, lintegral_smul_measure] at h
  change ENNReal.ofReal k⁻¹ * ∫⁻ a : ℝ, f a = ∫⁻ a : ℝ, f (k * a) at h
  have hmul : ENNReal.ofReal k * (∫⁻ a : ℝ, f (k * a)) =
      ∫⁻ a : ℝ, f (k * a) * ENNReal.ofReal k := by
    rw [mul_comm]
    exact (lintegral_mul_const'' (ENNReal.ofReal k) (hf.comp (by fun_prop)).aemeasurable).symm
  calc
    ∫⁻ t : ℝ, f (k * t) * ENNReal.ofReal k
        = ENNReal.ofReal k * (∫⁻ t : ℝ, f (k * t)) := hmul.symm
    _ = ENNReal.ofReal k * (ENNReal.ofReal k⁻¹ * ∫⁻ u : ℝ, f u) := by rw [← h]
    _ = (ENNReal.ofReal k * ENNReal.ofReal k⁻¹) * ∫⁻ u : ℝ, f u := by rw [mul_assoc]
    _ = ∫⁻ u : ℝ, f u := by
        have hcoef : ENNReal.ofReal k * ENNReal.ofReal k⁻¹ = 1 := by
          rw [← ENNReal.ofReal_mul (le_of_lt hk)]
          have hkne : k ≠ 0 := ne_of_gt hk
          have : k * k⁻¹ = 1 := mul_inv_cancel₀ hkne
          rw [this, ENNReal.ofReal_one]
        rw [hcoef, one_mul]

private lemma lintegral_scale_inv_mul (x : ℝ) (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : ℝ, f (y / x) * ENNReal.ofReal x⁻¹ = ∫⁻ t : ℝ, f t := by
  have h := lintegral_comp_mul_mul_of_measurable x⁻¹ (inv_pos.mpr hx) hf
  calc
    ∫⁻ y : ℝ, f (y / x) * ENNReal.ofReal x⁻¹
        = ∫⁻ y : ℝ, f (x⁻¹ * y) * ENNReal.ofReal x⁻¹ := by
          apply lintegral_congr
          intro y
          rw [div_eq_mul_inv, mul_comm y x⁻¹]
    _ = ∫⁻ t : ℝ, f t := h

private lemma gammaPDFReal_mul_eq (a b r x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) (hyx : y < x) :
    gammaPDFReal a r y * gammaPDFReal b r (x - y)
      = gammaPDFReal (a + b) r x * (1 / x) * betaPDFReal a b (y / x) := by
  have hxle : 0 ≤ x := hx.le
  have hyle : 0 ≤ y := hy.le
  have hxmy : 0 ≤ x - y := sub_nonneg.mpr hyx.le
  have hqpos : 0 < y / x := div_pos hy hx
  have hqlt : y / x < 1 := (div_lt_one hx).mpr hyx
  unfold gammaPDFReal
  rw [if_pos hyle, if_pos hxmy, if_pos hxle]
  unfold betaPDFReal ProbabilityTheory.beta
  rw [if_pos ⟨hqpos, hqlt⟩]
  have hxne : x ≠ 0 := ne_of_gt hx
  have hqeq : 1 - y / x = (x - y) / x := by field_simp
  rw [hqeq]
  have hdivpow1 : ((x - y) / x) ^ (b - 1) = (x - y) ^ (b - 1) / x ^ (b - 1) :=
    Real.div_rpow hxmy hxle _
  have hdivpow2 : (y / x) ^ (a - 1) = y ^ (a - 1) / x ^ (a - 1) :=
    Real.div_rpow hyle hxle _
  rw [hdivpow1, hdivpow2]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hgab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp [hxne, hga, hgb, hgab]
  have hexp : Real.exp (-(r * y)) * Real.exp (-(r * (x - y))) = Real.exp (-(r * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrpow : r ^ a * r ^ b = r ^ (a + b) := (Real.rpow_add hr a b).symm
  have hxpow : x * x ^ (a - 1) * x ^ (b - 1) = x ^ (a + b - 1) := by
    calc x * x ^ (a - 1) * x ^ (b - 1)
        = x ^ (1 : ℝ) * x ^ (a - 1) * x ^ (b - 1) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (a - 1)) * x ^ (b - 1) := by rw [← Real.rpow_add hx]
      _ = x ^ (((1 : ℝ) + (a - 1)) + (b - 1)) := by rw [← Real.rpow_add hx]
      _ = x ^ (a + b - 1) := by congr 1; ring
  calc
    r ^ a * Real.exp (-(r * y)) * r ^ b * x * Real.exp (-(r * (x - y))) * x ^ (a - 1) * x ^ (b - 1)
        = (r ^ a * r ^ b) * (x * x ^ (a - 1) * x ^ (b - 1)) *
            (Real.exp (-(r * y)) * Real.exp (-(r * (x - y)))) := by ring
    _ = r ^ (a + b) * x ^ (a + b - 1) * Real.exp (-(r * x)) := by
        rw [hrpow, hxpow, hexp]

private lemma gammaPDF_lconvolution_ae (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) =ᵐ[volume] gammaPDF (a + b) r := by
  classical
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0
  have hxne : x ≠ 0 := hx0
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos
  · rw [lconvolution_def]
    have hae : ∀ᵐ y : ℝ ∂volume,
        gammaPDF a r y * gammaPDF b r (-y + x) = 0 := by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy0
      rcases lt_or_gt_of_ne hy0 with hyneg | hypos
      · rw [gammaPDF_of_neg hyneg, zero_mul]
      · have hxy : x - y < 0 := by linarith
        have : -y + x = x - y := by ring
        rw [this, gammaPDF_of_neg hxy, mul_zero]
    rw [lintegral_congr_ae hae]
    simp only [lintegral_zero]
    exact (gammaPDF_of_neg hxneg).symm
  · rw [lconvolution_def]
    have hae : ∀ᵐ y : ℝ ∂volume,
        gammaPDF a r y * gammaPDF b r (-y + x) =
          gammaPDF (a + b) r x *
            (ENNReal.ofReal x⁻¹ * betaPDF a b (y / x)) := by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0,
        Measure.ae_ne (volume : Measure ℝ) x] with y hy0 hyxne
      by_cases hypos : 0 < y
      · by_cases hyx : y < x
        · have hxmy : 0 ≤ x - y := sub_nonneg.mpr hyx.le
          have hneg : -y + x = x - y := by ring
          rw [hneg]
          unfold gammaPDF betaPDF
          rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr y)]
          have hxinv : 0 ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
          have hβnonneg : 0 ≤ betaPDFReal a b (y / x) :=
            (betaPDFReal_pos (div_pos hypos hxpos) ((div_lt_one hxpos).mpr hyx) ha hb).le
          rw [← ENNReal.ofReal_mul hxinv, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) hr x)]
          congr 1
          simpa [one_div, mul_assoc] using gammaPDFReal_mul_eq a b r x y ha hb hr hxpos hypos hyx
        · have hyxle : x ≤ y := le_of_not_gt hyx
          have hyxlt : x < y := lt_of_le_of_ne hyxle (Ne.symm hyxne)
          have hxyneg : x - y < 0 := by linarith
          have hneg : -y + x = x - y := by ring
          rw [hneg, gammaPDF_of_neg hxyneg, mul_zero]
          have hβ0 : betaPDF a b (y / x) = 0 := by
            apply betaPDF_eq_zero_of_one_le
            exact (one_le_div hxpos).mpr hyxle
          rw [hβ0, mul_zero, mul_zero]
      · have hyle : y ≤ 0 := le_of_not_gt hypos
        have hyneg : y < 0 := lt_of_le_of_ne hyle hy0
        rw [gammaPDF_of_neg hyneg, zero_mul]
        have hqnonpos : y / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hyle hxpos.le
        have hβ0 : betaPDF a b (y / x) = 0 := betaPDF_eq_zero_of_nonpos hqnonpos
        rw [hβ0, mul_zero, mul_zero]
    rw [lintegral_congr_ae hae]
    have hmeas_inner : Measurable (fun y : ℝ => ENNReal.ofReal x⁻¹ * betaPDF a b (y / x)) := by
      have hpath : Measurable (fun y : ℝ => y / x) := measurable_id.div_const x
      exact measurable_const.mul ((measurable_betaPDFReal a b).ennreal_ofReal.comp hpath)
    rw [lintegral_const_mul (gammaPDF (a + b) r x) hmeas_inner]
    have hinner : ∫⁻ y : ℝ, ENNReal.ofReal x⁻¹ * betaPDF a b (y / x) =
        ∫⁻ y : ℝ, betaPDF a b (y / x) * ENNReal.ofReal x⁻¹ := by
      apply lintegral_congr
      intro y
      rw [mul_comm]
    have hmeas_beta : Measurable (betaPDF a b) :=
      (measurable_betaPDFReal a b).ennreal_ofReal
    rw [hinner, lintegral_scale_inv_mul x hxpos hmeas_beta,
      lintegral_betaPDF_eq_one ha hb]
    simp

private lemma gammaMeasure_conv (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    gammaMeasure a r ∗ gammaMeasure b r = gammaMeasure (a + b) r := by
  have hf : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hg : Measurable (gammaPDF b r) := (measurable_gammaPDFReal b r).ennreal_ofReal
  change (volume.withDensity (gammaPDF a r)) ∗ (volume.withDensity (gammaPDF b r)) =
    volume.withDensity (gammaPDF (a + b) r)
  rw [conv_withDensity_eq_lconvolution (f := gammaPDF a r) (g := gammaPDF b r) hf hg]
  rw [withDensity_congr_ae (gammaPDF_lconvolution_ae a b r ha hb hr)]


private lemma rpow_sq_neg_half (x : ℝ) :
    (x ^ 2 : ℝ) ^ (-(1 / 2) : ℝ) = |x|⁻¹ := by
  rw [show (-(1 / 2) : ℝ) = -(1 / 2 : ℝ) by ring]
  rw [Real.rpow_neg (sq_nonneg x) (1 / 2 : ℝ)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

private lemma half_rpow_half : ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ))) = (Real.sqrt 2)⁻¹ := by
  rw [← Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = (Real.sqrt 2)⁻¹ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnn : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ hnn hnn2).mp hsq

private lemma sqrt_two_pi_eq : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
  rw [Real.sqrt_mul (by positivity)]

private lemma gammaPDFReal_half_sq (x : ℝ) (hx : x ≠ 0) :
    |2 * x| * gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) = 2 * gaussianPDFReal 0 1 x := by
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := by positivity
  unfold gammaPDFReal
  rw [ite_eq_left hx2]
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by ring,
    rpow_sq_neg_half x, half_rpow_half, Real.Gamma_one_half_eq]
  have h2abs : |2 * x| = 2 * |x| := by rw [abs_mul]; norm_num
  rw [h2abs]
  rw [sqrt_two_pi_eq]
  field_simp [habs, hsqrt2, hsqrtpi]

private lemma gaussianPDF_eq_sq (x : ℝ) (hx : x ≠ 0) :
    ENNReal.ofReal |2 * x| * gammaPDF (1 / 2) (1 / 2) (x ^ 2) = 2 * gaussianPDF 0 1 x := by
  have ht : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hγ : gammaPDF (1 / 2) (1 / 2) (x ^ 2) =
      ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) (x ^ 2)) := by
    unfold gammaPDF gammaPDFReal
    rw [ite_eq_left ht]
  rw [show gaussianPDF 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 x) from rfl]
  rw [hγ, ← ENNReal.ofReal_mul (abs_nonneg (2 * x))]
  have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal (gaussianPDFReal 0 1 x) =
      ENNReal.ofReal (2 * gaussianPDFReal 0 1 x) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hmul, gammaPDFReal_half_sq x hx]

private lemma gaussianPDF_neg_eq (x : ℝ) :
    gaussianPDF (0 : ℝ) (1 : ℝ≥0) (-x) = gaussianPDF 0 1 x := by
  unfold gaussianPDF gaussianPDFReal
  congr 1
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring_nf

private lemma gammaPDF_half_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    gammaPDF (1 / 2) (1 / 2) x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact gammaPDF_of_neg hlt
  · rw [gammaPDF_of_nonneg le_rfl]
    rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by ring]
    rw [Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    simp

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  convert h using 1
  norm_num

private lemma sq_monotoneOn_Ioi : MonotoneOn (fun x : ℝ => x ^ 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact pow_le_pow_left₀ (le_of_lt hx) hxy 2

private lemma sq_antitoneOn_Iio : AntitoneOn (fun x : ℝ => x ^ 2) (Set.Iio 0) := by
  intro x hx y hy hxy
  have hx' : x < 0 := hx
  have hy' : y < 0 := hy
  have hxy' : x ≤ y := hxy
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy') (neg_nonneg.mpr (le_of_lt hy'))]

private lemma sq_image_Ioi : (fun x : ℝ => x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sq_pos_of_pos (show 0 < x from hx)
  · intro hy
    exact ⟨Real.sqrt y, Real.sqrt_pos_of_pos hy, Real.sq_sqrt hy.le⟩

private lemma sq_image_Iio : (fun x : ℝ => x ^ 2) '' Set.Iio 0 = Set.Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x < 0 := hx
    exact sq_pos_of_ne_zero (ne_of_lt hx')
  · intro hy
    refine ⟨-Real.sqrt y, neg_lt_zero.mpr (Real.sqrt_pos_of_pos hy), ?_⟩
    simp [Real.sq_sqrt hy.le]

private lemma lintegral_neg_image (f : ℝ → ℝ≥0∞) (hf : Measurable f) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ x in (fun x : ℝ => -x) '' A, f x = ∫⁻ x in A, f (-x) := by
  have hAm : MeasurableSet ((fun x : ℝ => -x) '' A) :=
    measurableEmbedding_neg.measurableSet_image.mpr hA
  rw [← lintegral_indicator hAm, ← lintegral_indicator hA]
  have hmap : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  have h := lintegral_map (μ := (volume : Measure ℝ))
    (f := ((fun x : ℝ => -x) '' A).indicator f) (g := fun x : ℝ => -x)
    (Measurable.indicator hf hAm) measurable_neg
  rw [hmap] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · have hx' : (-x) ∈ (fun y : ℝ => -y) '' A := ⟨x, hx, rfl⟩
    simp [Set.indicator, hx, hx']
  · have hx' : (-x) ∉ (fun y : ℝ => -y) '' A := by
      rintro ⟨y, hyA, hyx⟩
      have hyx' : y = x := by linarith
      exact hx (hyx' ▸ hyA)
    simp [Set.indicator, hx, hx']

private lemma lintegral_gaussianPDF_eq_sq (S : Set ℝ) (hS : MeasurableSet S) :
    ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' S, gaussianPDF (0 : ℝ) (1 : ℝ≥0) x
      = ∫⁻ y in S, gammaPDF (1 / 2) (1 / 2) y := by
  classical
  let h : ℝ → ℝ≥0∞ := gammaPDF (1 / 2) (1 / 2)
  let g : ℝ → ℝ≥0∞ := gaussianPDF (0 : ℝ) (1 : ℝ≥0)
  let u : ℝ → ℝ≥0∞ := S.indicator h
  let P : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' S
  have hP : MeasurableSet P := (measurable_id.pow_const 2) hS
  have hPpos : MeasurableSet (P ∩ Set.Ioi 0) := hP.inter measurableSet_Ioi
  have hPneg : MeasurableSet (P ∩ Set.Iio 0) := hP.inter measurableSet_Iio
  -- Basic set decompositions
  have hSsplit : S = (S ∩ Set.Ioi 0) ∪ (S ∩ Set.Iic 0) := by
    ext y
    constructor
    · intro hy
      by_cases h0 : 0 < y
      · exact Or.inl ⟨hy, h0⟩
      · exact Or.inr ⟨hy, le_of_not_gt h0⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hPsplit : P = (P ∩ Set.Ioi 0) ∪ (P ∩ Set.Iic 0) := by
    ext y
    constructor
    · intro hy
      by_cases h0 : 0 < y
      · exact Or.inl ⟨hy, h0⟩
      · exact Or.inr ⟨hy, le_of_not_gt h0⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  -- Step 1: negative/zero part of S contributes 0
  have hSnonpos : ∫⁻ y in S ∩ Set.Iic 0, h y = 0 := by
    apply setLIntegral_eq_zero
    · exact hS.inter measurableSet_Iic
    · intro y hy
      exact gammaPDF_half_eq_zero_of_nonpos hy.2
  have hdisjS : Disjoint (S ∩ Set.Ioi 0) (S ∩ Set.Iic 0) := by
    rw [Set.disjoint_iff]
    intro y hy
    have h1 : 0 < y := hy.1.2
    have h2 : y ≤ 0 := hy.2.2
    linarith
  have hSpos : ∫⁻ y in S, h y = ∫⁻ y in S ∩ Set.Ioi 0, h y := by
    conv_lhs => rw [hSsplit]
    rw [lintegral_union (hS.inter measurableSet_Iic) hdisjS, hSnonpos, add_zero]
  -- Step 2: identify integral over S ∩ Ioi0 with integral of u over Ioi0
  have hu_pos : ∫⁻ y in S ∩ Set.Ioi 0, h y = ∫⁻ y in Set.Ioi 0, u y := by
    rw [← lintegral_indicator (hS.inter measurableSet_Ioi),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    simp only [u, Set.indicator]
    by_cases hyS : y ∈ S <;> by_cases hy0 : y ∈ Set.Ioi (0 : ℝ) <;> simp [hyS, hy0]
  -- Step 3: monotone change on positive reals
  have hchange_pos :
      ∫⁻ y in Set.Ioi 0, u y =
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (2 * x) * u (x ^ 2) := by
    have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => x ^ 2) (f' := fun x => 2 * x)
      measurableSet_Ioi
      (fun x hx => (hasDerivAt_sq x).hasDerivWithinAt)
      sq_monotoneOn_Ioi u
    rw [sq_image_Ioi] at h
    exact h
  -- Step 4: convert integrand on Ioi0 to 2 * g on P ∩ Ioi0
  have hposR :
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (2 * x) * u (x ^ 2) =
        ∫⁻ x in P ∩ Set.Ioi 0, ENNReal.ofReal (2 : ℝ) * g x := by
    have h1 : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (2 * x) * u (x ^ 2) =
        ∫⁻ x in P ∩ Set.Ioi 0, ENNReal.ofReal (2 * x) * h (x ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hPpos]
      refine lintegral_congr fun x => ?_
      simp only [Set.indicator]
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
      · by_cases hxP : x ∈ P
        · have hmem : x ∈ P ∩ Set.Ioi 0 := ⟨hxP, hx0⟩
          have hxS : x ^ 2 ∈ S := hxP
          simp [u, h, Set.indicator, hx0, hxP, hmem, hxS]
        · have hmem : x ∉ P ∩ Set.Ioi 0 := fun h => hxP h.1
          have hxS_not : x ^ 2 ∉ S := fun h => hxP h
          simp [u, h, Set.indicator, hx0, hmem, hxS_not]
      · have hmem : x ∉ P ∩ Set.Ioi 0 := fun h => hx0 h.2
        simp [Set.indicator, hx0, hmem]
    rw [h1]
    refine setLIntegral_congr_fun hPpos fun x hx => ?_
    have hxpos : 0 < x := hx.2
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have h2abs : |2 * x| = 2 * x := abs_of_pos (by positivity)
    have hpt := gaussianPDF_eq_sq x hxne
    rw [h2abs] at hpt
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h2eq] at hpt
    simpa [h, g] using hpt
  -- Step 5: antitone change on negative reals
  have hchange_neg :
      ∫⁻ y in Set.Ioi 0, u y =
        ∫⁻ x in Set.Iio 0, ENNReal.ofReal (-(2 * x)) * u (x ^ 2) := by
    have h := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      (s := Set.Iio (0 : ℝ)) (f := fun x : ℝ => x ^ 2) (f' := fun x => 2 * x)
      measurableSet_Iio
      (fun x hx => (hasDerivAt_sq x).hasDerivWithinAt)
      sq_antitoneOn_Iio u
    rw [sq_image_Iio] at h
    exact h
  have hnegR :
      ∫⁻ x in Set.Iio 0, ENNReal.ofReal (-(2 * x)) * u (x ^ 2) =
        ∫⁻ x in P ∩ Set.Iio 0, ENNReal.ofReal (2 : ℝ) * g x := by
    have h1 : ∫⁻ x in Set.Iio 0, ENNReal.ofReal (-(2 * x)) * u (x ^ 2) =
        ∫⁻ x in P ∩ Set.Iio 0, ENNReal.ofReal (-(2 * x)) * h (x ^ 2) := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator hPneg]
      refine lintegral_congr fun x => ?_
      simp only [Set.indicator]
      by_cases hx0 : x ∈ Set.Iio (0 : ℝ)
      · by_cases hxP : x ∈ P
        · have hmem : x ∈ P ∩ Set.Iio 0 := ⟨hxP, hx0⟩
          have hxS : x ^ 2 ∈ S := hxP
          simp [u, h, Set.indicator, hx0, hxP, hmem, hxS]
        · have hmem : x ∉ P ∩ Set.Iio 0 := fun h => hxP h.1
          have hxS_not : x ^ 2 ∉ S := fun h => hxP h
          simp [u, h, Set.indicator, hx0, hmem, hxS_not]
      · have hmem : x ∉ P ∩ Set.Iio 0 := fun h => hx0 h.2
        simp [u, h, Set.indicator, hx0, hmem]
    rw [h1]
    refine setLIntegral_congr_fun hPneg fun x hx => ?_
    have hxneg : x < 0 := hx.2
    have hxne : x ≠ 0 := ne_of_lt hxneg
    have h2abs : |2 * x| = -(2 * x) := by
      rw [abs_of_neg (by linarith : 2 * x < 0)]
    have hpt := gaussianPDF_eq_sq x hxne
    rw [h2abs] at hpt
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h2eq] at hpt
    simpa [h, g] using hpt
  -- Step 6: relate positive and negative branch integrals by symmetry
  have hP_negimg : (fun x : ℝ => -x) '' (P ∩ Set.Iio 0) = P ∩ Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxP : x ∈ P := hx.1
      have hxneg : x < 0 := hx.2
      have hsq : (-x) ^ 2 = x ^ 2 := by ring
      have hyP : -x ∈ P := by
        show (-x) ^ 2 ∈ S
        rw [hsq]
        exact hxP
      have hpos : -x ∈ Set.Ioi (0 : ℝ) := by
        change 0 < -x
        exact neg_pos.mpr hxneg
      exact ⟨hyP, hpos⟩
    · rintro ⟨hyP, hypos⟩
      have hypos' : 0 < y := hypos
      refine ⟨-y, ⟨?_, ?_⟩, by ring⟩
      · show (-y) ^ 2 ∈ S
        have hsq : (-y) ^ 2 = y ^ 2 := by ring
        rw [hsq]
        exact hyP
      · change -y < 0
        exact neg_lt_zero.mpr hypos' 
  have hg_meas : Measurable g := (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => gaussianPDF_neg_eq x
  have hPneg_eq : ∫⁻ x in P ∩ Set.Iio 0, g x = ∫⁻ x in P ∩ Set.Ioi 0, g x := by
    have h := lintegral_neg_image g hg_meas (P ∩ Set.Iio 0) hPneg
    rw [hP_negimg] at h
    have h2 : ∫⁻ x in P ∩ Set.Iio 0, g (-x) = ∫⁻ x in P ∩ Set.Iio 0, g x :=
      setLIntegral_congr_fun hPneg fun x _ => hg_even x
    rw [h2] at h
    exact h.symm
  -- Combine
  have hdisjP : Disjoint (P ∩ Set.Ioi 0) (P ∩ Set.Iic 0) := by
    rw [Set.disjoint_iff]
    intro y hy
    have h1 : 0 < y := hy.1.2
    have h2 : y ≤ 0 := hy.2.2
    linarith
  have hPpos_neg_split : ∫⁻ x in P ∩ Set.Iic 0, g x = ∫⁻ x in P ∩ Set.Iio 0, g x := by
    have hIic : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    have hset : P ∩ Set.Iic (0 : ℝ) = (P ∩ Set.Iio 0) ∪ (P ∩ ({0} : Set ℝ)) := by
      rw [hIic, Set.inter_union_distrib_left]
    have hdisj : Disjoint (P ∩ Set.Iio 0) (P ∩ ({0} : Set ℝ)) := by
      rw [Set.disjoint_iff]
      intro y hy
      have hylt : y < 0 := hy.1.2
      have hyeq : y = 0 := hy.2.2
      linarith
    conv_lhs => rw [hset]
    rw [lintegral_union (hP.inter (measurableSet_singleton 0)) hdisj]
    have hzero : ∫⁻ x in P ∩ ({0} : Set ℝ), g x = 0 := by
      apply setLIntegral_measure_zero
      exact measure_mono_null Set.inter_subset_right Real.volume_singleton
    rw [hzero, add_zero]
  have hP_split : (∫⁻ x in P, g x) =
      (∫⁻ x in P ∩ Set.Ioi 0, g x) + (∫⁻ x in P ∩ Set.Iio 0, g x) := by
    conv_lhs => rw [hPsplit]
    rw [lintegral_union (hP.inter measurableSet_Iic) hdisjP, hPpos_neg_split]
  have h2mul : ENNReal.ofReal (2 : ℝ) = (1 : ℝ≥0∞) + 1 := by norm_num
  have hmain : ∫⁻ y in S, h y = ∫⁻ x in P, g x := by
    calc
      ∫⁻ y in S, h y
          = ∫⁻ y in S ∩ Set.Ioi 0, h y := hSpos
      _ = ∫⁻ y in Set.Ioi 0, u y := hu_pos
      _ = ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (2 * x) * u (x ^ 2) := hchange_pos
      _ = ∫⁻ x in P ∩ Set.Ioi 0, ENNReal.ofReal (2 : ℝ) * g x := hposR
      _ = ENNReal.ofReal (2 : ℝ) * ∫⁻ x in P ∩ Set.Ioi 0, g x := by
            rw [lintegral_const_mul (ENNReal.ofReal (2 : ℝ)) hg_meas]
      _ = (∫⁻ x in P ∩ Set.Ioi 0, g x) + (∫⁻ x in P ∩ Set.Ioi 0, g x) := by
            rw [h2mul, add_mul]
            simp
      _ = ∫⁻ x in P, g x := by
            rw [hP_split, hPneg_eq]
  exact hmain.symm



private lemma gaussianReal_sq_eq_gamma :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => x ^ 2) =
      gammaMeasure (1 / 2) (1 / 2) := by
  apply Measure.ext
  intro S hS
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [Measure.map_apply hmeas_sq hS]
  rw [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hR : gammaMeasure (1 / 2) (1 / 2) S =
      ∫⁻ y in S, gammaPDF (1 / 2) (1 / 2) y := by
    change (volume.withDensity (gammaPDF (1 / 2) (1 / 2))) S = _
    rw [withDensity_apply _ hS]
  rw [hR]
  exact lintegral_gaussianPDF_eq_sq S hS


private noncomputable def piG (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianReal (0 : ℝ) (1 : ℝ≥0))

private instance piG_isProbability (k : ℕ) : IsProbabilityMeasure (piG k) := by
  dsimp [piG]
  infer_instance

private def sqSum (k : ℕ) : (Fin k → ℝ) → ℝ :=
  fun x => ∑ i : Fin k, (x i) ^ 2

private lemma measurable_sqSum (k : ℕ) : Measurable (sqSum k) := by
  unfold sqSum
  refine Finset.measurable_sum Finset.univ ?_
  intro i _
  exact (measurable_pi_apply i).pow_const 2

private lemma map_add_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {F : α → ℝ} {G : β → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    (μ.prod ν).map (fun p : α × β => F p.1 + G p.2) =
      (μ.map F) ∗ (ν.map G) := by
  have hfun : (fun p : α × β => F p.1 + G p.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map F G := rfl
  rw [hfun, ← Measure.map_map (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 + q.2)
      (hF.prodMap hG), ← Measure.map_prod_map μ ν hF hG]
  rfl

private lemma piG_map_sqSum_one :
    (piG 1).map (sqSum 1) = gammaMeasure (1 / 2) (1 / 2) := by
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1)) (piG 1)
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal (0 : ℝ) (1 : ℝ≥0)) 0
  have hfun : sqSum 1 = (fun t : ℝ => t ^ 2) ∘ Function.eval (0 : Fin 1) := by
    funext x
    simp [sqSum, Fin.sum_univ_one]
  rw [hfun, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ => t ^ 2)
      (measurable_pi_apply (0 : Fin 1))]
  rw [hmp.map_eq, gaussianReal_sq_eq_gamma]

private lemma piG_map_sqSum_step (k : ℕ) (hk : 1 ≤ k)
    (ih : (piG k).map (sqSum k) = gammaMeasure ((k : ℝ) / 2) (1 / 2)) :
    (piG (k + 1)).map (sqSum (k + 1)) =
      gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) := by
  let α : Fin (k + 1) → Type := fun _ => ℝ
  let e := MeasurableEquiv.piFinSuccAbove α 0
  have hmp : MeasurePreserving e (piG (k + 1))
      ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (piG k)) := by
    dsimp [e, α, piG]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal (0 : ℝ) (1 : ℝ≥0)) 0
  let f : ℝ × (Fin k → ℝ) → ℝ := fun p => p.1 ^ 2 + sqSum k p.2
  have hf : Measurable f := by
    dsimp [f]
    exact ((measurable_id.pow_const 2).comp measurable_fst).add
      ((measurable_sqSum k).comp measurable_snd)
  have hsq_eq : sqSum (k + 1) = f ∘ e := by
    funext x
    dsimp [f, e, sqSum]
    rw [Fin.sum_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_zero, Fin.tail]
  have he_meas : Measurable e := e.measurable
  calc
    (piG (k + 1)).map (sqSum (k + 1))
        = (piG (k + 1)).map (f ∘ e) := by rw [hsq_eq]
    _ = ((piG (k + 1)).map e).map f := by
          rw [← Measure.map_map hf he_meas]
    _ = ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (piG k)).map f := by rw [hmp.map_eq]
    _ = ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun t : ℝ => t ^ 2)) ∗
          ((piG k).map (sqSum k)) := by
          have h := map_add_prod (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)) (ν := piG k)
            (F := fun t : ℝ => t ^ 2) (G := sqSum k)
            (by fun_prop) (measurable_sqSum k)
          simpa [f] using h
    _ = gammaMeasure (1 / 2) (1 / 2) ∗ gammaMeasure ((k : ℝ) / 2) (1 / 2) := by
          rw [gaussianReal_sq_eq_gamma, ih]
    _ = gammaMeasure (1 / 2 + (k : ℝ) / 2) (1 / 2) := by
          exact gammaMeasure_conv (1 / 2) ((k : ℝ) / 2) (1 / 2)
            (by norm_num) (by positivity) (by norm_num)
    _ = gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) := by
          congr 2
          push_cast
          ring

private lemma piG_map_sqSum_succ : ∀ n : ℕ,
    (piG (n + 1)).map (sqSum (n + 1)) =
      gammaMeasure (((n + 1 : ℕ) : ℝ) / 2) (1 / 2)
  | 0 => by simpa using piG_map_sqSum_one
  | n + 1 => by
      simpa [Nat.add_assoc] using
        piG_map_sqSum_step (n + 1) (by omega) (piG_map_sqSum_succ n)

private lemma piG_map_sqSum (k : ℕ) (hk : 1 ≤ k) :
    (piG k).map (sqSum k) = gammaMeasure ((k : ℝ) / 2) (1 / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  exact piG_map_sqSum_succ n


private lemma sum_sq_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (Z : Fin k → Ω → ℝ)
    (hZ : ∀ i : Fin k, HasLaw (Z i) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) P)
    (hind : iIndepFun Z P) :
    HasLaw (fun ω => ∑ i : Fin k, (Z i ω) ^ 2)
      (gammaMeasure ((k : ℝ) / 2) (1 / 2)) P := by
  have hjoint : HasLaw (fun ω i => Z i ω) (piG k) P :=
    iIndepFun.hasLaw_pi hZ hind
  have hsq : HasLaw (sqSum k) (gammaMeasure ((k : ℝ) / 2) (1 / 2)) (piG k) :=
    ⟨(measurable_sqSum k).aemeasurable, piG_map_sqSum k hk⟩
  have hcomp := hsq.comp hjoint
  exact hcomp.congr (Filter.Eventually.of_forall fun ω => by
    simp [sqSum, Function.comp_def])

private lemma ratio_integrand_real_eq (a b r t v : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) (hv : 0 < v) :
    gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v)
      = (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)) *
          (v ^ (a + b - 1) * Real.exp (-((r * (1 + (a / b) * t)) * v))) := by
  have habpos : 0 < a / b := div_pos ha hb
  have hkv : 0 < (a / b) * v * t := mul_pos (mul_pos habpos hv) ht
  have hv0 : 0 ≤ v := hv.le
  have hkv0 : 0 ≤ (a / b) * v * t := hkv.le
  have hvb : 0 ≤ (a / b) * v := mul_nonneg habpos.le hv0
  have hvt : 0 ≤ v * t := mul_nonneg hv0 ht.le
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  unfold gammaPDFReal
  rw [ite_eq_left hv0, ite_eq_left hkv0]
  have hxt : ((a / b) * v * t) ^ (a - 1) = (a / b) ^ (a - 1) * v ^ (a - 1) * t ^ (a - 1) := by
    rw [show (a / b) * v * t = ((a / b) * v) * t by ring]
    rw [Real.mul_rpow hvb ht.le, Real.mul_rpow habpos.le hv0]
  rw [hxt]
  field_simp [hga, hgb]
  have hrcomb : r ^ b * r ^ a = r ^ (a + b) := by
    rw [mul_comm, ← Real.rpow_add hr]
  have hvcomb : v ^ (b - 1) * v * v ^ (a - 1) = v ^ (a + b - 1) := by
    have hv1 : v ^ (b - 1) * v = v ^ b := by
      calc v ^ (b - 1) * v
          = v ^ (b - 1) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v ^ ((b - 1) + 1) := by rw [← Real.rpow_add hv]
        _ = v ^ b := by congr 1; ring
    calc v ^ (b - 1) * v * v ^ (a - 1)
        = v ^ b * v ^ (a - 1) := by rw [hv1]
      _ = v ^ (b + (a - 1)) := by rw [← Real.rpow_add hv]
      _ = v ^ (a + b - 1) := by congr 1; ring
  have hab : a * (a / b) ^ (a - 1) = b * (a / b) ^ a := by
    have hxcomb : (a / b) ^ (a - 1) * (a / b) = (a / b) ^ a := by
      calc (a / b) ^ (a - 1) * (a / b)
          = (a / b) ^ (a - 1) * (a / b) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (a / b) ^ ((a - 1) + 1) := by rw [← Real.rpow_add habpos]
        _ = (a / b) ^ a := by congr 1; ring
    calc a * (a / b) ^ (a - 1)
        = b * (a / b) * (a / b) ^ (a - 1) := by field_simp [hb.ne']
      _ = b * ((a / b) ^ (a - 1) * (a / b)) := by ring
      _ = b * (a / b) ^ a := by rw [hxcomb]
  have hexpcomb : Real.exp (-(r * v)) * Real.exp (-(r * v * a * t / b))
      = Real.exp (-(r * v * (b + a * t) / b)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hb.ne']
    ring
  calc
    r ^ b * v ^ (b - 1) * v * Real.exp (-(r * v)) * r ^ a * a * (a / b) ^ (a - 1) * v ^ (a - 1) *
        Real.exp (-(r * v * a * t / b))
      = (r ^ b * r ^ a) * (v ^ (b - 1) * v * v ^ (a - 1)) * (a * (a / b) ^ (a - 1)) *
          (Real.exp (-(r * v)) * Real.exp (-(r * v * a * t / b))) := by ring
    _ = r ^ (a + b) * v ^ (a + b - 1) * (b * (a / b) ^ a) *
          Real.exp (-(r * v * (b + a * t) / b)) := by
          rw [hrcomb, hvcomb, hab, hexpcomb]
    _ = b * r ^ (a + b) * (a / b) ^ a * v ^ (a + b - 1) *
          Real.exp (-(r * v * (b + a * t) / b)) := by ring


private lemma ratio_v_integral_real (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) :
    ∫ v : ℝ in Set.Ioi 0,
        gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v)
      = (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)) *
          ((1 / (r * (1 + (a / b) * t))) ^ (a + b) * Real.Gamma (a + b)) := by
  let C : ℝ := r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)
  let R : ℝ := r * (1 + (a / b) * t)
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hcongr : ∫ v : ℝ in Set.Ioi 0,
        gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v)
      = ∫ v : ℝ in Set.Ioi 0, C * (v ^ (a + b - 1) * Real.exp (-(R * v))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hvpos : 0 < v := hv
    exact ratio_integrand_real_eq a b r t v ha hb hr ht hvpos
  calc
    ∫ v : ℝ in Set.Ioi 0,
        gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v)
        = ∫ v : ℝ in Set.Ioi 0, C * (v ^ (a + b - 1) * Real.exp (-(R * v))) := hcongr
    _ = C * ∫ v : ℝ in Set.Ioi 0, v ^ (a + b - 1) * Real.exp (-(R * v)) := by
          rw [integral_const_mul]
    _ = C * ((1 / R) ^ (a + b) * Real.Gamma (a + b)) := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + b) hR]
    _ = (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)) *
          ((1 / (r * (1 + (a / b) * t))) ^ (a + b) * Real.Gamma (a + b)) := by
          rfl


private lemma ratio_v_integral_eq_fPDF (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) :
    (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)) *
        ((1 / (r * (1 + (a / b) * t))) ^ (a + b) * Real.Gamma (a + b))
      = fPDF (2 * a) (2 * b) t := by
  unfold fPDF
  rw [ite_eq_left ht]
  have h1pt : 0 < 1 + (a / b) * t := by positivity
  have hRpos : 0 < r * (1 + (a / b) * t) := mul_pos hr h1pt
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hgab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hA : 2 * a + 2 * b = 2 * (a + b) := by ring
  have hdiv1 : 2 * a / (2 * b) = a / b := by field_simp [hb.ne']
  rw [show (2 * a + 2 * b) / 2 = a + b by ring,
      show (2 * a) / 2 = a by ring,
      show (2 * b) / 2 = b by ring,
      show -(2 * a + 2 * b) / 2 = -(a + b) by ring]
  rw [hdiv1]
  rw [show (1 / (r * (1 + (a / b) * t))) = (r * (1 + (a / b) * t))⁻¹ by ring]
  rw [Real.inv_rpow hRpos.le, Real.mul_rpow hr.le h1pt.le]
  rw [mul_inv_rev, ← Real.rpow_neg h1pt.le (a + b)]
  have hrpow_ne : r ^ (a + b) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp [hga, hgb, hgab, hrpow_ne, hb.ne']
  simp only [Real.rpow_eq_pow]



private lemma ratio_inner_measure (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (S : Set ℝ) (hS : MeasurableSet S) (v : ℝ) (hv : 0 < v) :
    gammaMeasure a r {u : ℝ | ((b / a) * u / v) ∈ S}
      = ∫⁻ t in S, gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) := by
  let k : ℝ := (a / b) * v
  have hk : 0 < k := by
    dsimp [k]
    exact mul_pos (div_pos ha hb) hv
  let P : Set ℝ := {u : ℝ | ((b / a) * u / v) ∈ S}
  have hP : MeasurableSet P := by
    have hm : Measurable (fun u : ℝ => (b / a) * u / v) := by fun_prop
    exact hS.preimage hm
  have hγ : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hfP : Measurable (P.indicator (gammaPDF a r)) := hγ.indicator hP
  have hkvt (t : ℝ) : ((b / a) * (k * t) / v) = t := by
    dsimp [k]
    field_simp [ha.ne', hb.ne', hv.ne']
  calc
    gammaMeasure a r P
        = ∫⁻ u in P, gammaPDF a r u := by
          change (volume.withDensity (gammaPDF a r)) P = _
          rw [withDensity_apply _ hP]
    _ = ∫⁻ u : ℝ, P.indicator (gammaPDF a r) u := by
          rw [lintegral_indicator hP]
    _ = ∫⁻ t : ℝ, (P.indicator (gammaPDF a r)) (k * t) * ENNReal.ofReal k := by
          rw [lintegral_comp_mul_mul_of_measurable k hk hfP]
    _ = ∫⁻ t in S, gammaPDF a r (k * t) * ENNReal.ofReal k := by
          rw [← lintegral_indicator hS]
          apply lintegral_congr
          intro t
          have hmem : k * t ∈ P ↔ t ∈ S := by
            simp [P, hkvt t]
          by_cases ht : t ∈ S
          · have hmem_t : k * t ∈ P := hmem.mpr ht
            simp [Set.indicator, ht, hmem_t]
          · have hmem_t : k * t ∉ P := fun h => ht (hmem.mp h)
            simp [Set.indicator, ht, hmem_t]


private lemma ratio_integrableOn (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) :
    IntegrableOn (fun v : ℝ =>
        gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v))
      (Set.Ioi 0) volume := by
  let C : ℝ := r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * (a / b) ^ a * t ^ (a - 1)
  let R : ℝ := r * (1 + (a / b) * t)
  have h1pt : 0 < 1 + (a / b) * t := by positivity
  have hR : 0 < R := by dsimp [R]; exact mul_pos hr h1pt
  have hbase : IntegrableOn (fun v : ℝ => v ^ (a + b - 1) * Real.exp (-(R * v))) (Set.Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a + b - 1) (b := R)
      (by linarith : -1 < a + b - 1) (by norm_num : (0 : ℝ) < 1) hR
    simpa [Real.rpow_one] using h
  have hC : IntegrableOn (fun v : ℝ => C * (v ^ (a + b - 1) * Real.exp (-(R * v))))
      (Set.Ioi 0) volume := by
    change Integrable (fun v : ℝ => C * (v ^ (a + b - 1) * Real.exp (-(R * v))))
      (volume.restrict (Set.Ioi 0))
    exact (show Integrable (fun v : ℝ => v ^ (a + b - 1) * Real.exp (-(R * v)))
      (volume.restrict (Set.Ioi 0)) from hbase).const_mul C
  refine hC.congr_fun ?_ measurableSet_Ioi
  intro v hv
  have hvpos : 0 < v := hv
  have h := ratio_integrand_real_eq a b r t v ha hb hr ht hvpos
  dsimp [C, R]
  exact h.symm

private lemma ratio_inner_v_integral (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) :
    ∫⁻ v : ℝ in Set.Ioi 0,
        gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
      = ENNReal.ofReal (fPDF (2 * a) (2 * b) t) := by
  let f : ℝ → ℝ := fun v =>
    gammaPDFReal b r v * gammaPDFReal a r ((a / b) * v * t) * ((a / b) * v)
  have hpt : ∀ v ∈ Set.Ioi 0,
      gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
        = ENNReal.ofReal (f v) := by
    intro v hv
    have hvpos : 0 < v := hv
    have hab : 0 < a / b := div_pos ha hb
    have hargpos : 0 < (a / b) * v * t := mul_pos (mul_pos hab hvpos) ht
    have hknonneg : 0 ≤ (a / b) * v := (mul_pos hab hvpos).le
    have h1 : 0 ≤ gammaPDFReal b r v := gammaPDFReal_nonneg (a := b) hb hr v
    have h2 : 0 ≤ gammaPDFReal a r ((a / b) * v * t) :=
      gammaPDFReal_nonneg (a := a) ha hr _
    change ENNReal.ofReal (gammaPDFReal b r v) *
        ENNReal.ofReal (gammaPDFReal a r ((a / b) * v * t)) *
        ENNReal.ofReal ((a / b) * v) = ENNReal.ofReal (f v)
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
  have hlin : ∫⁻ v : ℝ in Set.Ioi 0,
        gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
      = ∫⁻ v : ℝ in Set.Ioi 0, ENNReal.ofReal (f v) :=
    setLIntegral_congr_fun measurableSet_Ioi hpt
  have hint : IntegrableOn f (Set.Ioi 0) volume := ratio_integrableOn a b r t ha hb hr ht
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hvpos : 0 < v := hv
    have hab : 0 < a / b := div_pos ha hb
    have h1 : 0 ≤ gammaPDFReal b r v := gammaPDFReal_nonneg (a := b) hb hr v
    have h2 : 0 ≤ gammaPDFReal a r ((a / b) * v * t) :=
      gammaPDFReal_nonneg (a := a) ha hr _
    have hk : 0 ≤ (a / b) * v := (mul_pos hab hvpos).le
    dsimp [f]
    positivity
  have hconv := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioi 0))
    (f := f) hint hnn
  -- hconv : ofReal (∫ v in Ioi0, f v) = ∫⁻ v in Ioi0, ofReal (f v)
  rw [hlin, ← hconv]
  congr 1
  rw [ratio_v_integral_real a b r t ha hb hr ht]
  exact ratio_v_integral_eq_fPDF a b r t ha hb hr ht


private lemma ratio_indicator_integral_eq (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (S : Set ℝ) (hS : MeasurableSet S) (v : ℝ) :
    (∫⁻ t : ℝ, S.indicator (fun t : ℝ =>
        if 0 < v then gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) else 0) t) =
      if 0 < v then ∫⁻ t in S, gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
      else 0 := by
  by_cases hv : 0 < v
  · rw [if_pos hv, lintegral_indicator hS]
    apply setLIntegral_congr_fun hS
    intro t _
    simp [hv]
  · rw [if_neg hv]
    have hzero : (fun t : ℝ =>
        S.indicator (fun t : ℝ =>
          if 0 < v then gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) else 0) t) =
        fun _ => 0 := by
      funext t
      simp [hv]
    rw [hzero]
    simp

private lemma ratio_inner_v_integral_zero_of_neg (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (ht : t < 0) :
    ∫⁻ v : ℝ in Set.Ioi 0,
        gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
      = 0 := by
  apply setLIntegral_eq_zero measurableSet_Ioi
  intro v hv
  have hvpos : 0 < v := hv
  have hab : 0 < a / b := div_pos ha hb
  have hargneg : (a / b) * v * t < 0 := mul_neg_of_pos_of_neg (mul_pos hab hvpos) ht
  change gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) = 0
  rw [gammaPDF_of_neg hargneg]
  simp

private lemma gamma_ratio_map_eq (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map
      (fun p : ℝ × ℝ => (b / a) * p.1 / p.2) =
      fMeasure (2 * a) (2 * b) := by
  classical
  haveI : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  haveI : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  let F : ℝ × ℝ → ℝ := fun p => (b / a) * p.1 / p.2
  have hF : Measurable F := by
    dsimp [F]
    exact (measurable_const.mul measurable_fst).div measurable_snd
  let K : ℝ → ℝ → ℝ≥0∞ := fun v t =>
    if 0 < v then gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) else 0
  let I : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ v : ℝ in Set.Ioi 0,
      gammaPDF b r v * gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)
  have hγa : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hγb : Measurable (gammaPDF b r) := (measurable_gammaPDFReal b r).ennreal_ofReal
  have hK_meas : Measurable (Function.uncurry K) := by
    have hcond : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioi (0 : ℝ)} :=
      measurable_fst measurableSet_Ioi
    have h1 : Measurable (fun p : ℝ × ℝ => (a / b) * p.1 * p.2) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((a / b) * p.1)) := by
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
    have hprod : Measurable (fun p : ℝ × ℝ =>
        gammaPDF a r ((a / b) * p.1 * p.2) * ENNReal.ofReal ((a / b) * p.1)) :=
      (hγa.comp h1).mul h2
    change Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 then gammaPDF a r ((a / b) * p.1 * p.2) *
        ENNReal.ofReal ((a / b) * p.1) else 0)
    exact Measurable.ite hcond hprod measurable_const
  have hgb_fin : ∀ v : ℝ, gammaPDF b r v ≠ ∞ := by
    intro v
    change ENNReal.ofReal (gammaPDFReal b r v) ≠ ∞
    exact ENNReal.ofReal_ne_top
  apply Measure.ext
  intro S hS
  let J : ℝ → ℝ → ℝ≥0∞ := fun v t =>
    gammaPDF b r v * S.indicator (K v) t
  have hJ_meas : Measurable (Function.uncurry J) := by
    have hScond : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S} := measurable_snd hS
    have hK' : Measurable (fun p : ℝ × ℝ => K p.1 p.2) := hK_meas
    have hcond2 : Measurable (fun p : ℝ × ℝ => if p.2 ∈ S then K p.1 p.2 else 0) :=
      Measurable.ite hScond hK' measurable_const
    have hHmeas : Measurable (fun p : ℝ × ℝ =>
        gammaPDF b r p.1 * (if p.2 ∈ S then K p.1 p.2 else 0)) :=
      (hγb.comp measurable_fst).mul hcond2
    have hJe : Function.uncurry J = fun p : ℝ × ℝ =>
        gammaPDF b r p.1 * (if p.2 ∈ S then K p.1 p.2 else 0) := by
      funext p
      rcases p with ⟨v, t⟩
      simp [J, Function.uncurry, Set.indicator]
    rw [hJe]
    exact hHmeas
  have hstep1 : ((gammaMeasure a r).prod (gammaMeasure b r)).map F S =
      ∫⁻ v : ℝ, gammaMeasure a r {u : ℝ | F (u, v) ∈ S} ∂gammaMeasure b r := by
    rw [Measure.map_apply hF hS]
    exact Measure.prod_apply_symm (hF hS)
  have hstep2 : ∫⁻ v : ℝ, gammaMeasure a r {u : ℝ | F (u, v) ∈ S} ∂gammaMeasure b r =
      ∫⁻ v : ℝ, gammaPDF b r v * gammaMeasure a r {u : ℝ | F (u, v) ∈ S} := by
    let g : ℝ → ℝ≥0∞ := fun v => gammaMeasure a r {u : ℝ | F (u, v) ∈ S}
    have h := lintegral_withDensity_eq_lintegral_mul_non_measurable (μ := (volume : Measure ℝ))
      (f := gammaPDF b r) hγb
      (Filter.Eventually.of_forall fun _ => by
        change ENNReal.ofReal (gammaPDFReal b r _) < ∞
        exact ENNReal.ofReal_lt_top) g
    change ∫⁻ v : ℝ, g v ∂(volume.withDensity (gammaPDF b r)) = ∫⁻ v : ℝ, gammaPDF b r v * g v
    simpa [g, Pi.mul_apply] using h
  have hstep3 : ∫⁻ v : ℝ, gammaPDF b r v * gammaMeasure a r {u : ℝ | F (u, v) ∈ S} =
      ∫⁻ v : ℝ, gammaPDF b r v * (∫⁻ t : ℝ, S.indicator (K v) t) := by
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with v hv0
    rw [ratio_indicator_integral_eq a b r ha hb hr S hS v]
    rcases lt_or_gt_of_ne hv0 with hvneg | hvpos
    · have hgb0 : gammaPDF b r v = 0 := gammaPDF_of_neg hvneg
      rw [if_neg (not_lt.mpr hvneg.le), hgb0, zero_mul, zero_mul]
    · rw [if_pos hvpos]
      have hI := ratio_inner_measure a b r ha hb hr S hS v hvpos
      have hI' : gammaMeasure a r {u : ℝ | F (u, v) ∈ S} =
          ∫⁻ t in S, gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v) := by
        simpa [F] using hI
      rw [hI']
  have hstep4 : ∫⁻ v : ℝ, gammaPDF b r v * (∫⁻ t : ℝ, S.indicator (K v) t) =
      ∫⁻ v : ℝ, ∫⁻ t : ℝ, J v t := by
    apply lintegral_congr
    intro v
    exact (lintegral_const_mul' (gammaPDF b r v) (S.indicator (K v)) (hgb_fin v)).symm
  have hstep5 : ∫⁻ v : ℝ, ∫⁻ t : ℝ, J v t =
      ∫⁻ t : ℝ, ∫⁻ v : ℝ, J v t := by
    exact lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := J) hJ_meas.aemeasurable
  have hInner_t : ∀ t : ℝ, ∫⁻ v : ℝ, J v t = if t ∈ S then I t else 0 := by
    intro t
    by_cases ht : t ∈ S
    · rw [if_pos ht]
      have hfun : (fun v : ℝ => J v t) =
          (Set.Ioi 0).indicator (fun v : ℝ => gammaPDF b r v *
            gammaPDF a r ((a / b) * v * t) * ENNReal.ofReal ((a / b) * v)) := by
        funext v
        dsimp [J, K]
        simp only [Set.indicator]
        by_cases hv : 0 < v <;> simp [ht, hv, mul_assoc]
      rw [hfun, lintegral_indicator measurableSet_Ioi]
    · rw [if_neg ht]
      have hzero : (fun v : ℝ => J v t) = fun _ => 0 := by
        funext v
        simp [J, Set.indicator, ht]
      rw [hzero]
      simp
  have hstep7 : ∫⁻ t : ℝ, ∫⁻ v : ℝ, J v t =
      ∫⁻ t : ℝ, if t ∈ S then I t else 0 := by
    apply lintegral_congr
    intro t
    exact hInner_t t
  have hstep8 : ∫⁻ t : ℝ, (if t ∈ S then I t else 0) = ∫⁻ t in S, I t := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ S <;> simp [Set.indicator, ht]
  have hI_ae : (fun t : ℝ => S.indicator I t) =ᵐ[volume]
      (fun t : ℝ => S.indicator (fun t : ℝ => ENNReal.ofReal (fPDF (2 * a) (2 * b) t)) t) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht0
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have hI0 : I t = 0 := ratio_inner_v_integral_zero_of_neg a b r t ha hb hr htneg
      have hf0 : fPDF (2 * a) (2 * b) t = 0 := by
        unfold fPDF
        rw [if_neg (not_lt.mpr htneg.le)]
      simp [Set.indicator, hI0, hf0]
    · have hIval : I t = ENNReal.ofReal (fPDF (2 * a) (2 * b) t) :=
        ratio_inner_v_integral a b r t ha hb hr htpos
      by_cases htS : t ∈ S <;> simp [Set.indicator, htS, hIval]
  have hRHS_eq : ∫⁻ t in S, I t =
      ∫⁻ t in S, ENNReal.ofReal (fPDF (2 * a) (2 * b) t) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS]
    exact lintegral_congr_ae hI_ae
  have hfR : fMeasure (2 * a) (2 * b) S =
      ∫⁻ t in S, ENNReal.ofReal (fPDF (2 * a) (2 * b) t) := by
    change (volume.withDensity (fun x : ℝ => ENNReal.ofReal (fPDF (2 * a) (2 * b) x))) S = _
    rw [withDensity_apply _ hS]
  change ((gammaMeasure a r).prod (gammaMeasure b r)).map F S = fMeasure (2 * a) (2 * b) S
  calc
    ((gammaMeasure a r).prod (gammaMeasure b r)).map F S
        = ∫⁻ v : ℝ, gammaMeasure a r {u : ℝ | F (u, v) ∈ S} ∂gammaMeasure b r := hstep1
    _ = ∫⁻ v : ℝ, gammaPDF b r v * gammaMeasure a r {u : ℝ | F (u, v) ∈ S} := hstep2
    _ = ∫⁻ v : ℝ, gammaPDF b r v * (∫⁻ t : ℝ, S.indicator (K v) t) := hstep3
    _ = ∫⁻ v : ℝ, ∫⁻ t : ℝ, J v t := hstep4
    _ = ∫⁻ t : ℝ, ∫⁻ v : ℝ, J v t := hstep5
    _ = ∫⁻ t : ℝ, if t ∈ S then I t else 0 := hstep7
    _ = ∫⁻ t in S, I t := hstep8
    _ = ∫⁻ t in S, ENNReal.ofReal (fPDF (2 * a) (2 * b) t) := hRHS_eq
    _ = fMeasure (2 * a) (2 * b) S := hfR.symm


private lemma map_prod_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} {H : ℝ → ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hH : Measurable (Function.uncurry H)) :
    (μ.prod ν).map (fun p : α × β => H (f p.1) (g p.2)) =
      ((μ.map f).prod (ν.map g)).map (Function.uncurry H) := by
  have h1 : (fun p : α × β => H (f p.1) (g p.2)) =
      Function.uncurry H ∘ Prod.map f g := rfl
  rw [h1, ← Measure.map_map hH (hf.prodMap hg), ← Measure.map_prod_map μ ν hf hg]

private noncomputable def statVec (m : ℕ) : (Fin (m + 1) → ℝ) → ℝ :=
  fun x => (m : ℝ) * (x 0) ^ 2 / ∑ i : Fin m, (x i.succ) ^ 2

private lemma piG_map_statVec (m : ℕ) (hm : 1 ≤ m) :
    (piG (m + 1)).map (statVec m) = fMeasure 1 (m : ℝ) := by
  let α : Fin (m + 1) → Type := fun _ => ℝ
  let e := MeasurableEquiv.piFinSuccAbove α 0
  have hmp : MeasurePreserving e (piG (m + 1))
      ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (piG m)) := by
    dsimp [e, α, piG]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal (0 : ℝ) (1 : ℝ≥0)) 0
  let Hm : ℝ → ℝ → ℝ := fun u v => (m : ℝ) * u / v
  have hHm : Measurable (Function.uncurry Hm) := by
    change Measurable (fun q : ℝ × ℝ => (m : ℝ) * q.1 / q.2)
    exact (measurable_const.mul measurable_fst).div measurable_snd
  have hstat_eq : statVec m =
      (fun p : ℝ × (Fin m → ℝ) => Hm (p.1 ^ 2) (sqSum m p.2)) ∘ e := by
    funext x
    dsimp [statVec, Hm, sqSum]
    simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_zero, Fin.tail]
  have hfun_meas : Measurable (fun p : ℝ × (Fin m → ℝ) => Hm (p.1 ^ 2) (sqSum m p.2)) := by
    have hsq : Measurable (fun p : ℝ × (Fin m → ℝ) => p.1 ^ 2) := by fun_prop
    have htail : Measurable (fun p : ℝ × (Fin m → ℝ) => sqSum m p.2) :=
      (measurable_sqSum m).comp measurable_snd
    have hun : Measurable (fun q : ℝ × ℝ => Hm q.1 q.2) := hHm
    exact hun.comp (hsq.prodMk htail)
  calc
    (piG (m + 1)).map (statVec m)
        = (piG (m + 1)).map
            ((fun p : ℝ × (Fin m → ℝ) => Hm (p.1 ^ 2) (sqSum m p.2)) ∘ e) := by
          rw [hstat_eq]
    _ = ((piG (m + 1)).map e).map
            (fun p : ℝ × (Fin m → ℝ) => Hm (p.1 ^ 2) (sqSum m p.2)) := by
          rw [← Measure.map_map hfun_meas e.measurable]
    _ = ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (piG m)).map
            (fun p : ℝ × (Fin m → ℝ) => Hm (p.1 ^ 2) (sqSum m p.2)) := by
          rw [hmp.map_eq]
    _ = (((gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun t : ℝ => t ^ 2)).prod
          ((piG m).map (sqSum m))).map (Function.uncurry Hm) := by
          exact map_prod_comp (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)) (ν := piG m)
            (f := fun t : ℝ => t ^ 2) (g := sqSum m) (H := Hm)
            (by fun_prop) (measurable_sqSum m) hHm
    _ = ((gammaMeasure (1 / 2) (1 / 2)).prod
          (gammaMeasure ((m : ℝ) / 2) (1 / 2))).map
            (fun q : ℝ × ℝ => (m : ℝ) * q.1 / q.2) := by
          rw [gaussianReal_sq_eq_gamma, piG_map_sqSum m hm]
          rfl
    _ = fMeasure (2 * (1 / 2)) (2 * ((m : ℝ) / 2)) := by
          have hcoef : ((m : ℝ) / 2) / (1 / 2) = (m : ℝ) := by ring
          simpa [hcoef] using gamma_ratio_map_eq (1 / 2) ((m : ℝ) / 2) (1 / 2)
            (by norm_num) (by positivity) (by norm_num)
    _ = fMeasure 1 (m : ℝ) := by
          have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          have h2 : (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by ring
          rw [h1, h2]


private lemma measurable_statVec (m : ℕ) : Measurable (statVec m) := by
  unfold statVec
  have h0 : Measurable (fun x : Fin (m + 1) → ℝ => (x 0) ^ 2) :=
    (measurable_pi_apply (0 : Fin (m + 1))).pow_const 2
  have hsum : Measurable (fun x : Fin (m + 1) → ℝ => ∑ i : Fin m, (x i.succ) ^ 2) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro i _
    exact (measurable_pi_apply i.succ).pow_const 2
  exact (measurable_const.mul h0).div hsum

theorem p2_9 : p2_9_stmt := by
  intro Ω _ P _ n hn X hX hind
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let Y : Fin (m + 1) → Ω → ℝ := fun i => X i.val
  have hYlaw : ∀ i : Fin (m + 1), HasLaw (Y i) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) P :=
    fun i => hX i.val
  have hYind : iIndepFun Y P := by
    have hinj : Function.Injective (fun i : Fin (m + 1) => i.val) := Fin.val_injective
    exact hind.precomp hinj
  have hjoint : HasLaw (fun ω (i : Fin (m + 1)) => Y i ω) (piG (m + 1)) P :=
    iIndepFun.hasLaw_pi hYlaw hYind
  have hstatLaw : HasLaw (statVec m) (fMeasure 1 (m : ℝ)) (piG (m + 1)) :=
    ⟨(measurable_statVec m).aemeasurable, piG_map_statVec m hm⟩
  have hcomp := hstatLaw.comp hjoint
  have hm1 : m + 1 - 1 = m := by omega
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
    push_cast
    ring
  rw [hm1, hcast]
  refine hcomp.congr (Filter.Eventually.of_forall fun ω => ?_)
  dsimp [statVec, Function.comp_def, Y]
  have hsum : (∑ i : Fin m, (X ((i : ℕ) + 1) ω) ^ 2) =
      ∑ i ∈ Finset.range m, (X (i + 1) ω) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (X (i + 1) ω) ^ 2) m]
  rw [hsum]

end

end awesome_exams.ma212.final.y2022_spring.p2_9
