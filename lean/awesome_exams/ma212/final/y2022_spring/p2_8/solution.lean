module

public import awesome_exams.ma212.final.y2022_spring.p2_8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_8

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory ENNReal

public section

private lemma integral_mul_exp_neg_mul_sq_Ioi (c : ℝ) (hc : 0 < c) :
    ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(c * x ^ 2)) = 1 / (2 * c) := by
  let f : ℝ → ℝ := fun x => -(1 / (2 * c)) * Real.exp (-(c * x ^ 2))
  let f' : ℝ → ℝ := fun x => x * Real.exp (-(c * x ^ 2))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x _
    have hinner : HasDerivAt (fun y : ℝ => -(c * y ^ 2)) (-c * (2 * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h2 := h1.const_mul (-c)
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
    have h3 : HasDerivAt (fun y : ℝ => -(1 / (2 * c)) * Real.exp (-(c * y ^ 2)))
        (-(1 / (2 * c)) * (Real.exp (-(c * x ^ 2)) * (-c * (2 * x)))) x :=
      hinner.exp.const_mul (-(1 / (2 * c)))
    have hdeq : (-(1 / (2 * c)) * (Real.exp (-(c * x ^ 2)) * (-c * (2 * x))))
        = f' x := by
      simp only [f']
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp [hcne]
    exact h3.congr_deriv hdeq
  have hint : IntegrableOn f' (Set.Ioi (0 : ℝ)) := by
    have h : Integrable (fun x : ℝ => x * Real.exp (-c * x ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq hc
    have hcongr : (fun x : ℝ => x * Real.exp (-c * x ^ 2))
        = f' := by
      ext x
      simp only [f']
      congr 1
      ring_nf
    rw [hcongr] at h
    exact h.integrableOn
  have htop : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hmul : Filter.Tendsto (fun x : ℝ => c * x ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc hp
    have hnegc : Filter.Tendsto (fun x : ℝ => -(c * x ^ 2)) Filter.atTop Filter.atBot := by
      have := (Filter.tendsto_neg_atTop_atBot (G := ℝ)).comp hmul
      simpa [Function.comp_def] using this
    have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-(c * x ^ 2))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hnegc
    have h3 := h2.const_mul (-(1 / (2 * c)))
    simpa [f] using h3
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) hderiv hint htop
  have hf0 : f 0 = -(1 / (2 * c)) := by simp [f]
  rw [hres, hf0]
  field_simp [ne_of_gt hc]
  ring

private lemma integral_abs_mul_exp_neg_mul_sq (c : ℝ) (hc : 0 < c) :
    ∫ b : ℝ, |b| * Real.exp (-(c * b ^ 2)) = 1 / c := by
  let g : ℝ → ℝ := fun b => |b| * Real.exp (-(c * b ^ 2))
  have hg_int : Integrable g volume := by
    have h : Integrable (fun x : ℝ => |x * Real.exp (-c * x ^ 2)|) volume :=
      (integrable_mul_exp_neg_mul_sq hc).abs
    have hcongr : (fun x : ℝ => |x * Real.exp (-c * x ^ 2)|) = g := by
      ext x
      simp only [g, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      congr 1
      ring_nf
    rwa [hcongr] at h
  have hleft : IntegrableOn g (Set.Iic (0 : ℝ)) := hg_int.integrableOn
  have hright : IntegrableOn g (Set.Ioi (0 : ℝ)) := hg_int.integrableOn
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hleft hright
  have hneg : ∫ b : ℝ in Set.Iic 0, g b = ∫ b : ℝ in Set.Ioi 0, g b := by
    have hcomp : ∫ x : ℝ in Set.Ioi (0 : ℝ), g (-x) = ∫ x : ℝ in Set.Iic (0 : ℝ), g x := by
      simpa using integral_comp_neg_Ioi (0 : ℝ) g
    rw [← hcomp]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    simp only [g]
    rw [abs_neg]
    congr 1
    ring_nf
  have hpos : ∫ b : ℝ in Set.Ioi 0, g b = 1 / (2 * c) := by
    have hcongr : ∫ x : ℝ in Set.Ioi 0, g x
        = ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(c * x ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := hx
      simp only [g, abs_of_pos hx0]
    rw [hcongr]
    exact integral_mul_exp_neg_mul_sq_Ioi c hc
  have h2 : ∫ b : ℝ, g b = 2 * (1 / (2 * c)) := by
    rw [← hsplit, hneg, hpos]
    ring
  rw [h2]
  field_simp [ne_of_gt hc]


private noncomputable def vb (b : ℝ) : ℝ≥0 :=
  NNReal.mk ((1 / |b|) ^ 2) (sq_nonneg _)

private lemma nnreal_vb_eq (b : ℝ) (hb : b ≠ 0) :
    (1 : ℝ≥0) / NNReal.mk ((|b|) ^ 2) (sq_nonneg _) = vb b := by
  apply NNReal.eq
  simp only [vb, NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
  have habs : (0 : ℝ) < |b| := abs_pos.mpr hb
  field_simp [ne_of_gt habs]

private lemma gaussianReal_map_div_abs (b : ℝ) (hb : b ≠ 0) :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun a : ℝ => a / |b|) = gaussianReal 0 (vb b) := by
  rw [gaussianReal_map_div_const]
  have h : gaussianReal ((0 : ℝ) / |b|)
      ((1 : ℝ≥0) / NNReal.mk ((|b|) ^ 2) (sq_nonneg _)) = gaussianReal 0 (vb b) := by
    rw [zero_div, nnreal_vb_eq b hb]
  exact h

private lemma gaussianPDFReal_scaled (b t : ℝ) (hb : b ≠ 0) :
    gaussianPDFReal 0 (vb b) t = |b| * gaussianPDFReal 0 1 (|b| * t) := by
  have habs : (0 : ℝ) < |b| := abs_pos.mpr hb
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * ((1 / |b|) ^ 2))
      = Real.sqrt (2 * Real.pi) / |b| := by
    have hsq : (Real.sqrt (2 * Real.pi) / |b|) ^ 2
        = 2 * Real.pi * ((1 / |b|) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hpi.le]
      field_simp [ne_of_gt habs]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  unfold gaussianPDFReal
  simp only [vb, NNReal.coe_mk, NNReal.coe_one, sub_zero, mul_one]
  rw [hsqrt]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hsqrt_pos
  have habsne : |b| ≠ 0 := ne_of_gt habs
  field_simp [hsqrt_ne, habsne]


private lemma gaussianPDF_scaled (b t : ℝ) (hb : b ≠ 0) :
    gaussianPDF 0 (vb b) t = ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) := by
  unfold gaussianPDF
  rw [gaussianPDFReal_scaled b t hb]

private lemma gaussianPDFReal_0_1 (x : ℝ) :
    gaussianPDFReal 0 1 x
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  unfold gaussianPDFReal
  simp only [sub_zero, mul_one, NNReal.coe_one]

private lemma gaussianPDFReal_product (b t : ℝ) :
    gaussianPDFReal 0 1 b * (|b| * gaussianPDFReal 0 1 (|b| * t))
      = |b| / (2 * Real.pi) * Real.exp (-((1 + t ^ 2) * b ^ 2) / 2) := by
  rw [gaussianPDFReal_0_1 b, gaussianPDFReal_0_1 (|b| * t)]
  have hb2 : (|b| * t) ^ 2 = b ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
  rw [hb2]
  let A : ℝ := -(b ^ 2) / 2
  let B : ℝ := -(b ^ 2 * t ^ 2) / 2
  have hcoef : (Real.sqrt (2 * Real.pi))⁻¹ *
        (|b| * (Real.sqrt (2 * Real.pi))⁻¹) = |b| / (2 * Real.pi) := by
    have hsqpi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ *
        (|b| * (Real.sqrt (2 * Real.pi))⁻¹)
        = |b| * ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ := by
      field_simp [hne]
    rw [h1, hsqpi]
    ring
  have hexp : A + B = -((1 + t ^ 2) * b ^ 2) / 2 := by
    simp only [A, B]
    ring
  have hprod : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp A *
        (|b| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp B))
      = ((Real.sqrt (2 * Real.pi))⁻¹ *
          (|b| * (Real.sqrt (2 * Real.pi))⁻¹)) * (Real.exp A * Real.exp B) := by
    ring
  rw [hprod, hcoef, ← Real.exp_add, hexp]


private lemma gaussianPDF_product (b t : ℝ) (hb : b ≠ 0) :
    gaussianPDF 0 1 b * gaussianPDF 0 (vb b) t
      = ENNReal.ofReal (|b| / (2 * Real.pi) *
          Real.exp (-((1 + t ^ 2) * b ^ 2) / 2)) := by
  unfold gaussianPDF
  rw [gaussianPDFReal_scaled b t hb]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 b)]
  congr 1
  exact gaussianPDFReal_product b t

private lemma integrable_abs_mul_exp_neg_mul_sq (c : ℝ) (hc : 0 < c) :
    Integrable (fun b : ℝ => |b| * Real.exp (-(c * b ^ 2))) volume := by
  have h : Integrable (fun x : ℝ => |x * Real.exp (-c * x ^ 2)|) volume :=
    (integrable_mul_exp_neg_mul_sq hc).abs
  have hcongr : (fun x : ℝ => |x * Real.exp (-c * x ^ 2)|)
      = fun b : ℝ => |b| * Real.exp (-(c * b ^ 2)) := by
    ext x
    simp only [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    congr 1
    ring_nf
  rwa [hcongr] at h

private lemma lintegral_gaussian_ratio_density (t : ℝ) :
    ∫⁻ b : ℝ, ENNReal.ofReal (|b| / (2 * Real.pi) *
        Real.exp (-((1 + t ^ 2) * b ^ 2) / 2))
      = ENNReal.ofReal (1 / (Real.pi * (1 + t ^ 2))) := by
  let c : ℝ := (1 + t ^ 2) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℝ := fun b => |b| / (2 * Real.pi) *
    Real.exp (-((1 + t ^ 2) * b ^ 2) / 2)
  have hF_eq : F = fun b => (1 / (2 * Real.pi)) *
      (|b| * Real.exp (-(c * b ^ 2))) := by
    ext b
    simp only [F, c]
    rw [show -((1 + t ^ 2) * b ^ 2) / 2
        = -(((1 + t ^ 2) / 2) * b ^ 2) by ring]
    ring
  have hF_int : Integrable F volume := by
    rw [hF_eq]
    exact (integrable_abs_mul_exp_neg_mul_sq c hc).const_mul _
  have hF_nonneg : 0 ≤ᵐ[volume] F :=
    Filter.Eventually.of_forall fun b => by
      simp only [F]
      positivity
  have hF_val : ∫ b : ℝ, F b = 1 / (Real.pi * (1 + t ^ 2)) := by
    rw [hF_eq, integral_const_mul, integral_abs_mul_exp_neg_mul_sq c hc]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hcne : c ≠ 0 := ne_of_gt hc
    simp only [c] at hcne ⊢
    field_simp [hpi, hcne]
  have h := ofReal_integral_eq_lintegral_ofReal hF_int hF_nonneg
  change ∫⁻ b : ℝ, ENNReal.ofReal (F b)
      = ENNReal.ofReal (1 / (Real.pi * (1 + t ^ 2)))
  rw [← h, hF_val]


private lemma gaussianPDF_product_all (b t : ℝ) :
    gaussianPDF 0 1 b * ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t))
      = ENNReal.ofReal (|b| / (2 * Real.pi) *
          Real.exp (-((1 + t ^ 2) * b ^ 2) / 2)) := by
  by_cases hb : b = 0
  · subst b
    simp [gaussianPDF, gaussianPDFReal]
  · have h := gaussianPDF_product b t hb
    rwa [gaussianPDF_scaled b t hb] at h

private lemma inner_measure_eq (S : Set ℝ) (hS : MeasurableSet S) (b : ℝ) (hb : b ≠ 0) :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0))
        ((fun a : ℝ => (a, b)) ⁻¹'
          (fun p : ℝ × ℝ => p.1 / |p.2|) ⁻¹' S)
      = ∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) := by
  have habs : 0 < |b| := abs_pos.mpr hb
  have hvb : vb b ≠ 0 := by
    intro h0
    have hcast : ((vb b : ℝ≥0) : ℝ) = 0 := by rw [h0]; rfl
    have hval : ((vb b : ℝ≥0) : ℝ) = (1 / |b|) ^ 2 := rfl
    rw [hval] at hcast
    have hpos : 0 < (1 / |b|) ^ 2 := by
      exact pow_pos (div_pos one_pos habs) 2
    linarith
  have hdiv_meas : Measurable (fun a : ℝ => a / |b|) := by fun_prop
  calc (gaussianReal (0 : ℝ) (1 : ℝ≥0))
        ((fun a : ℝ => (a, b)) ⁻¹'
          (fun p : ℝ × ℝ => p.1 / |p.2|) ⁻¹' S)
      = (gaussianReal (0 : ℝ) (1 : ℝ≥0))
          ((fun a : ℝ => a / |b|) ⁻¹' S) := by
        congr 1
    _ = ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun a : ℝ => a / |b|)) S :=
        (Measure.map_apply hdiv_meas hS).symm
    _ = (gaussianReal 0 (vb b)) S := by rw [gaussianReal_map_div_abs b hb]
    _ = ∫⁻ t in S, gaussianPDF 0 (vb b) t := by
        exact gaussianReal_apply 0 hvb S
    _ = ∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) := by
        apply setLIntegral_congr_fun hS
        intro t _
        exact gaussianPDF_scaled b t hb

private lemma core_ratio_map_eq :
    ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))).map
        (fun p : ℝ × ℝ => p.1 / |p.2|)
      = cauchyMeasure 0 1 := by
  classical
  let μ : Measure ℝ := gaussianReal 0 1
  let f : ℝ × ℝ → ℝ := fun p => p.1 / |p.2|
  have hf_meas : Measurable f := by
    dsimp [f]
    exact measurable_fst.div (measurable_snd.abs)
  have hμ : μ = volume.withDensity (gaussianPDF 0 1) := by
    dsimp [μ]
    exact gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  apply Measure.ext
  intro S hS
  have hpre : MeasurableSet (f ⁻¹' S) := hf_meas hS
  change (μ.prod μ).map f S = cauchyMeasure 0 1 S
  rw [Measure.map_apply hf_meas hS]
  rw [Measure.prod_apply_symm (μ := μ) (ν := μ) hpre]
  haveI : NullSingletonClass μ := by
    dsimp [μ]
    exact nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hb_ae : ∀ᵐ b ∂μ, b ≠ 0 := Measure.ae_ne μ 0
  have hcongr_ae : ∀ᵐ b ∂μ,
      μ ((fun a : ℝ => (a, b)) ⁻¹' (f ⁻¹' S))
        = ∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) := by
    filter_upwards [hb_ae] with b hb
    exact inner_measure_eq S hS b hb
  rw [lintegral_congr_ae hcongr_ae]
  rw [hμ]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume
      (f := gaussianPDF 0 1) (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun b => gaussianPDF_lt_top)
      (fun b => ∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)))]
  let H : ℝ → ℝ → ℝ≥0∞ := fun b t => gaussianPDF 0 1 b *
      (if t ∈ S then ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) else 0)
  have hmove : ∀ b : ℝ,
      gaussianPDF 0 1 b * (∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)))
        = ∫⁻ t : ℝ, H b t := by
    intro b
    rw [← lintegral_indicator hS
      (fun t : ℝ => ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)))]
    rw [← lintegral_const_mul' (gaussianPDF 0 1 b) _ gaussianPDF_ne_top]
    apply lintegral_congr
    intro t
    dsimp [H]
    by_cases ht : t ∈ S
    · simp only [Set.indicator_of_mem ht, if_pos ht]
    · simp only [Set.indicator_of_notMem ht, if_neg ht, mul_zero]
  change ∫⁻ b : ℝ, gaussianPDF 0 1 b *
      (∫⁻ t in S, ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t))) ∂volume
      = cauchyMeasure 0 1 S
  simp_rw [hmove]
  change ∫⁻ b : ℝ, ∫⁻ t : ℝ, H b t ∂volume ∂volume = cauchyMeasure 0 1 S
  have hH_meas : Measurable (Function.uncurry H) := by
    dsimp [H]
    have h1 : Measurable (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1) :=
      (measurable_gaussianPDF 0 1).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ =>
        if p.2 ∈ S then ENNReal.ofReal (|p.1| * gaussianPDFReal 0 1 (|p.1| * p.2)) else 0) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S} := measurable_snd hS
      refine Measurable.ite hset ?_ measurable_const
      have hbase : Measurable (fun p : ℝ × ℝ => |p.1| * p.2) :=
        measurable_fst.abs.mul measurable_snd
      have hpdfcomp : Measurable (fun p : ℝ × ℝ => gaussianPDFReal 0 1 (|p.1| * p.2)) :=
        (measurable_gaussianPDFReal 0 1).comp hbase
      have hprod : Measurable (fun p : ℝ × ℝ =>
          |p.1| * gaussianPDFReal 0 1 (|p.1| * p.2)) :=
        measurable_fst.abs.mul hpdfcomp
      exact Measurable.ennreal_ofReal hprod
    exact h1.mul h2
  rw [lintegral_lintegral_swap (μ := volume) (ν := volume)
      (f := fun b t => H b t) hH_meas.aemeasurable]
  have hinner_t : ∀ t : ℝ, (∫⁻ b : ℝ, H b t ∂volume)
      = if t ∈ S then ENNReal.ofReal (1 / (Real.pi * (1 + t ^ 2))) else 0 := by
    intro t
    by_cases ht : t ∈ S
    · rw [if_pos ht]
      have hH_eq : (fun b : ℝ => H b t) = fun b : ℝ =>
          gaussianPDF 0 1 b * ENNReal.ofReal (|b| * gaussianPDFReal 0 1 (|b| * t)) := by
        ext b
        simp [H, ht]
      rw [hH_eq]
      trans ∫⁻ b : ℝ, ENNReal.ofReal (|b| / (2 * Real.pi) *
          Real.exp (-((1 + t ^ 2) * b ^ 2) / 2))
      · apply lintegral_congr
        intro b
        exact gaussianPDF_product_all b t
      · exact lintegral_gaussian_ratio_density t
    · rw [if_neg ht]
      have hzero : (fun b : ℝ => H b t) = fun _ => 0 := by
        ext b
        simp [H, ht]
      rw [hzero]
      simp
  calc ∫⁻ t : ℝ, ∫⁻ b : ℝ, H b t ∂volume ∂volume
      = ∫⁻ t : ℝ, (if t ∈ S then ENNReal.ofReal (1 / (Real.pi * (1 + t ^ 2))) else 0) := by
        apply lintegral_congr
        intro t
        exact hinner_t t
    _ = ∫⁻ t in S, ENNReal.ofReal (1 / (Real.pi * (1 + t ^ 2))) := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ S
        · simp only [Set.indicator_of_mem ht, if_pos ht]
        · simp only [Set.indicator_of_notMem ht, if_neg ht]
    _ = cauchyMeasure 0 1 S := by
        rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
        rw [withDensity_apply _ hS]
        apply setLIntegral_congr_fun hS
        intro t _
        simp only [cauchyPDF, cauchyPDFReal_def]
        congr 1
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
        norm_num
        ring


private lemma gaussianReal_div_eq_01 (v : ℝ≥0) (hv : 0 < (v : ℝ)) (c : ℝ)
    (hcdef : c = Real.sqrt (2 * (v : ℝ))) :
    gaussianReal 0 ((v + v) / NNReal.mk (c ^ 2) (sq_nonneg c)) = gaussianReal 0 (1 : ℝ≥0) := by
  rw [gaussianReal_ext_iff]
  constructor
  · norm_num
  · apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_add]
    rw [hcdef]
    have hsq : (Real.sqrt (2 * (v : ℝ))) ^ 2 = 2 * (v : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [hsq]
    field_simp
    ring

private lemma hasLaw_add_lambda {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω => X ω + Y ω) (μ ∗ ν) P := by
  have h := hXY.hasLaw_add hX hY
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  rw [Pi.add_apply]

private lemma reduction_laws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℝ≥0) (X : Fin 4 → Ω → ℝ)
    (hX : ∀ i : Fin 4, HasLaw (X i) (gaussianReal 1 v) P)
    (hind : iIndepFun X P) (hv : 0 < (v : ℝ)) :
    let c : ℝ := Real.sqrt (2 * (v : ℝ))
    HasLaw (fun ω => (X 0 ω - X 1 ω) / c) (gaussianReal 0 1) P ∧
    HasLaw (fun ω => (X 2 ω + X 3 ω - 2) / c) (gaussianReal 0 1) P ∧
    IndepFun (fun ω => (X 0 ω - X 1 ω) / c)
      (fun ω => (X 2 ω + X 3 ω - 2) / c) P := by
  intro c
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  let N1 : Ω → ℝ := -X 1
  have hN1 : HasLaw N1 (gaussianReal (-1) v) P := gaussianReal_neg (hX 1)
  have h01 : IndepFun (X 0) N1 P :=
    (hind.indepFun (show (0 : Fin 4) ≠ 1 by decide)).neg_right
  have hsumA0 : HasLaw (fun ω => X 0 ω + N1 ω) (gaussianReal 0 (v + v)) P := by
    have h := hasLaw_add_lambda (hX 0) hN1 h01
    rw [gaussianReal_conv_gaussianReal] at h
    simpa using h
  have hA0 : HasLaw (fun ω => X 0 ω - X 1 ω) (gaussianReal 0 (v + v)) P := by
    simpa [N1, Pi.neg_apply, sub_eq_add_neg] using hsumA0
  have h23 : IndepFun (X 2) (X 3) P := hind.indepFun (show (2 : Fin 4) ≠ 3 by decide)
  have hsumB0 : HasLaw (fun ω => X 2 ω + X 3 ω) (gaussianReal 2 (v + v)) P := by
    have h := hasLaw_add_lambda (hX 2) (hX 3) h23
    rw [gaussianReal_conv_gaussianReal] at h
    convert h using 2 <;> norm_num
  have hB0 : HasLaw (fun ω => X 2 ω + X 3 ω - 2) (gaussianReal 0 (v + v)) P := by
    simpa using gaussianReal_sub_const hsumB0 2
  have hAdiv := gaussianReal_div_const hA0 c
  have hBdiv := gaussianReal_div_const hB0 c
  have heq : gaussianReal (0 / c) ((v + v) / NNReal.mk (c ^ 2) (sq_nonneg c))
      = gaussianReal 0 1 := by
    rw [zero_div]
    exact gaussianReal_div_eq_01 v hv c rfl
  have hA : HasLaw (fun ω => (X 0 ω - X 1 ω) / c) (gaussianReal 0 1) P := by
    rw [heq] at hAdiv
    simpa using hAdiv
  have hB : HasLaw (fun ω => (X 2 ω + X 3 ω - 2) / c) (gaussianReal 0 1) P := by
    rw [heq] at hBdiv
    simpa using hBdiv
  refine ⟨hA, hB, ?_⟩
  let S : Finset (Fin 4) := {0, 1}
  let T : Finset (Fin 4) := {2, 3}
  have htuple := hind.indepFun_finset₀ S T (by decide) (fun i => (hX i).aemeasurable)
  let φ : (S → ℝ) → ℝ := fun f =>
    (f ⟨0, by decide⟩ - f ⟨1, by decide⟩) / c
  let ψ : (T → ℝ) → ℝ := fun g =>
    (g ⟨2, by decide⟩ + g ⟨3, by decide⟩ - 2) / c
  have hcomp := htuple.comp (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)
  have hleft : (φ ∘ fun (ω : Ω) (i : S) => X i ω)
      = fun ω => (X 0 ω - X 1 ω) / c := by
    ext ω
    simp [φ, Function.comp_def, S]
  have hright : (ψ ∘ fun (ω : Ω) (i : T) => X i ω)
      = fun ω => (X 2 ω + X 3 ω - 2) / c := by
    ext ω
    simp [ψ, Function.comp_def, T]
  rw [hleft, hright] at hcomp
  exact hcomp


theorem p2_8 : p2_8_stmt := by
  intro Ω _ P _ v X hX hind hv
  let c : ℝ := Real.sqrt (2 * (v : ℝ))
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hcne : c ≠ 0 := ne_of_gt hcpos
  let Afun : Ω → ℝ := fun ω => (X 0 ω - X 1 ω) / c
  let Bfun : Ω → ℝ := fun ω => (X 2 ω + X 3 ω - 2) / c
  have hred := reduction_laws P v X hX hind hv
  obtain ⟨hA0, hB0, hAB0⟩ := hred
  have hA : HasLaw Afun (gaussianReal 0 1) P := by
    simpa [Afun, c] using hA0
  have hB : HasLaw Bfun (gaussianReal 0 1) P := by
    simpa [Bfun, c] using hB0
  have hAB : IndepFun Afun Bfun P := by
    simpa [Afun, Bfun, c] using hAB0
  have hpair := IndepFun.hasLaw_prod hA hB hAB
  have hf_meas : Measurable (fun p : ℝ × ℝ => p.1 / |p.2|) := by
    exact measurable_fst.div measurable_snd.abs
  have hmap_comp : (fun ω : Ω => Afun ω / |Bfun ω|)
      = (fun p : ℝ × ℝ => p.1 / |p.2|) ∘ (fun ω : Ω => (Afun ω, Bfun ω)) := by
    ext ω
    rfl
  have hstat : HasLaw (fun ω : Ω => Afun ω / |Bfun ω|) (cauchyMeasure 0 1) P := by
    refine ⟨hf_meas.comp_aemeasurable hpair.aemeasurable, ?_⟩
    rw [hmap_comp]
    rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hpair.aemeasurable]
    rw [hpair.map_eq]
    exact core_ratio_map_eq
  refine hstat.congr (Filter.Eventually.of_forall fun ω => ?_)
  by_cases hden : X 2 ω + X 3 ω - 2 = 0
  · simp [stat8, Afun, Bfun, hden]
  · have hdenabs : 0 < |X 2 ω + X 3 ω - 2| := abs_pos.mpr hden
    simp only [stat8, Afun, Bfun]
    rw [abs_div, abs_of_pos hcpos]
    field_simp [hcne, hdenabs.ne']

end

end awesome_exams.ma212.final.y2022_spring.p2_8
