module

public import awesome_exams.ma212.final.y2022_fall.p2_9.statement
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace awesome_exams.ma212.final.y2022_fall.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory

public section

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



private lemma stat29_eq_sqSum {n : ℕ} (hn : 2 ≤ n) (μ σ : ℝ) (hσ : 0 < σ)
    (x : Fin n → ℝ) :
    stat29 n μ σ x = sqSum n (fun i : Fin n => (x i - μ) / σ) := by
  have hnpos : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnpos)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set s : ℝ := sampleMean n x with hs
  have hns : (n : ℝ) * s = ∑ i : Fin n, x i := by
    rw [hs]
    unfold sampleMean
    field_simp [hnR]
  have hsqmean : ∑ i : Fin n, (x i - s) ^ 2 =
      (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2 := by
    calc ∑ i : Fin n, (x i - s) ^ 2
        = ∑ i : Fin n, ((x i) ^ 2 - 2 * s * x i + s ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * s * (∑ i : Fin n, x i) +
            ∑ i : Fin n, s ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * s * ((n : ℝ) * s) +
            (n : ℝ) * s ^ 2 := by
          rw [hns]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2 := by
          ring
  have hexpand : ∑ i : Fin n, (x i - μ) ^ 2 =
      (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
        (n : ℝ) * μ ^ 2 := by
    calc ∑ i : Fin n, (x i - μ) ^ 2
        = ∑ i : Fin n, ((x i) ^ 2 - 2 * μ * x i + μ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
            ∑ i : Fin n, μ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
            (n : ℝ) * μ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsecond : ((n : ℝ) - 1) * sampleVariance n x =
      ∑ i : Fin n, (x i - s) ^ 2 := by
    rw [hs]
    unfold sampleVariance
    rw [← mul_assoc, mul_inv_cancel₀ hn1, one_mul]
  have hmain : (n : ℝ) * (s - μ) ^ 2 + ((n : ℝ) - 1) * sampleVariance n x =
      ∑ i : Fin n, (x i - μ) ^ 2 := by
    rw [hsecond, hsqmean, hexpand]
    have hmid : (n : ℝ) * (s - μ) ^ 2 +
        ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2) =
        (∑ i : Fin n, (x i) ^ 2) - 2 * μ * ((n : ℝ) * s) + (n : ℝ) * μ ^ 2 := by
      ring
    rw [hmid, hns]
  have hR : sqSum n (fun i : Fin n => (x i - μ) / σ) =
      (∑ i : Fin n, (x i - μ) ^ 2) / σ ^ 2 := by
    unfold sqSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hR]
  have hstat : stat29 n μ σ x =
      ((n : ℝ) * (s - μ) ^ 2 + ((n : ℝ) - 1) * sampleVariance n x) / σ ^ 2 := by
    unfold stat29
    rw [← add_div]
  rw [hstat, hmain]

theorem p2_9 : p2_9_stmt := by
  intro n hn μ σ hσ
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (x i - μ) / σ
  have hcoord : ∀ _ : Fin n,
      Measure.map (fun x : ℝ => (x - μ) / σ) (gaussianReal μ v) =
        gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
    intro _
    have hsub : Measure.map (fun x : ℝ => x - μ) (gaussianReal μ v) =
        gaussianReal 0 v := by
      simpa using (ProbabilityTheory.gaussianReal_map_sub_const (μ := μ) (v := v) μ)
    have hv_one : (NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg (σ⁻¹)) * v) = (1 : ℝ≥0) := by
      have hcoeeq : ((NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg (σ⁻¹)) * v : ℝ≥0) : ℝ) = 1 := by
        rw [NNReal.coe_mul, NNReal.coe_mk]
        change ((σ⁻¹) ^ 2 : ℝ) * (σ ^ 2) = 1
        field_simp [hσ.ne']
      exact NNReal.coe_inj.mp hcoeeq
    have hfun : (fun x : ℝ => (x - μ) / σ) =
        (fun x : ℝ => σ⁻¹ * x) ∘ (fun x : ℝ => x - μ) := by
      funext x
      rw [Function.comp_apply, div_eq_mul_inv, mul_comm]
    calc Measure.map (fun x : ℝ => (x - μ) / σ) (gaussianReal μ v)
        = Measure.map ((fun x : ℝ => σ⁻¹ * x) ∘ (fun x : ℝ => x - μ))
            (gaussianReal μ v) := by rw [hfun]
      _ = Measure.map (fun x : ℝ => σ⁻¹ * x)
            (Measure.map (fun x : ℝ => x - μ) (gaussianReal μ v)) := by
          rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ => σ⁻¹ * x)
            (by fun_prop : Measurable fun x : ℝ => x - μ)]
      _ = Measure.map (fun x : ℝ => σ⁻¹ * x) (gaussianReal 0 v) := by rw [hsub]
      _ = gaussianReal (σ⁻¹ * 0) (NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg (σ⁻¹)) * v) := by
          rw [ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) (c := σ⁻¹)]
      _ = gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
          rw [mul_zero, hv_one]
  have hmap_norm : (normalSampleMeasure n μ σ).map φ = piG n := by
    unfold normalSampleMeasure
    change Measure.map (fun x : Fin n → ℝ => fun i => (x i - μ) / σ)
      (Measure.pi (fun _ : Fin n => gaussianReal μ v)) = piG n
    have hf_aemeas : ∀ i : Fin n,
        AEMeasurable (fun x : ℝ => (x - μ) / σ) (gaussianReal μ v) := by
      intro i
      exact (by fun_prop : Measurable fun x : ℝ => (x - μ) / σ).aemeasurable
    haveI : ∀ i : Fin n, SigmaFinite
        (Measure.map (fun x : ℝ => (x - μ) / σ) (gaussianReal μ v)) := by
      intro i
      rw [hcoord i]
      infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal μ v)
      (f := fun _ : Fin n => fun x : ℝ => (x - μ) / σ) hf_aemeas]
    unfold piG
    exact congrArg Measure.pi (funext fun i => hcoord i)
  have hφmeas : Measurable φ := by
    apply measurable_pi_iff.mpr
    intro i
    fun_prop
  have hstat_eq : stat29 n μ σ = sqSum n ∘ φ := by
    funext x
    exact stat29_eq_sqSum hn μ σ hσ x
  calc (normalSampleMeasure n μ σ).map (stat29 n μ σ)
      = (normalSampleMeasure n μ σ).map (sqSum n ∘ φ) := by rw [hstat_eq]
    _ = ((normalSampleMeasure n μ σ).map φ).map (sqSum n) := by
        rw [Measure.map_map (measurable_sqSum n) hφmeas]
    _ = (piG n).map (sqSum n) := by rw [hmap_norm]
    _ = gammaMeasure ((n : ℝ) / 2) (1 / 2) := piG_map_sqSum n (by omega)
    _ = chiSquare n := by unfold chiSquare; rfl

end

end awesome_exams.ma212.final.y2022_fall.p2_9
