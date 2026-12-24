module

public import awesome_exams.ma212.final.y2019_spring.p1_5.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p1_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

private noncomputable def pairDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))

private lemma gaussianPDF_zero_one (x : ℝ) :
    ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) x =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)) := by
  unfold ProbabilityTheory.gaussianPDF ProbabilityTheory.gaussianPDFReal
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hsqrt : Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) = Real.sqrt (2 * Real.pi) := by norm_num
  rw [hsqrt]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [one_div]

private lemma pairDensity_gaussian (p : ℝ × ℝ) :
    ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) p.1 *
      ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) p.2 =
      pairDensity p := by
  rw [gaussianPDF_zero_one p.1, gaussianPDF_zero_one p.2]
  unfold pairDensity
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(p.1 ^ 2) / 2))]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hsqrtpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
    rw [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(p.1 ^ 2) / 2) *
        ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(p.2 ^ 2) / 2))
      = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 2)) := by
            field_simp [hsqrtpos.ne']
    _ = (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2) / 2 + -(p.2 ^ 2) / 2) := by
            rw [hsq, ← Real.exp_add]
    _ = (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
            congr 2
            ring

private lemma pairDensity_measurable : Measurable pairDensity := by
  unfold pairDensity
  fun_prop

private lemma measurable_gaussianPDF_zero_one :
    Measurable (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0)) := by
  unfold ProbabilityTheory.gaussianPDF
  exact ENNReal.measurable_ofReal.comp
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1)

private lemma stdNormal_eq_withDensity :
    stdNormal = volume.withDensity (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0)) := by
  unfold stdNormal
  exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)

private lemma normalPair_eq_withDensity :
    normalPair = (volume : Measure (ℝ × ℝ)).withDensity pairDensity := by
  unfold normalPair
  rw [stdNormal_eq_withDensity]
  rw [MeasureTheory.prod_withDensity measurable_gaussianPDF_zero_one measurable_gaussianPDF_zero_one]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume :=
    Measure.volume_eq_prod ℝ ℝ
  rw [← hvol]
  congr 1
  funext p
  exact pairDensity_gaussian p

private lemma measurable_Z1 : Measurable Z1 := by
  unfold Z1
  fun_prop

private lemma measurable_Z2 : Measurable Z2 := by
  unfold Z2
  fun_prop

private lemma measurable_Z3 : Measurable Z3 := by
  unfold Z3 Z1
  fun_prop

private lemma measurable_Z4 : Measurable Z4 := by
  unfold Z4
  fun_prop

private lemma polarCoord_symm_Z1_sq (q : ℝ × ℝ) :
    (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
  rw [polarCoord_symm_apply]
  change (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2
  nlinarith [Real.sin_sq_add_cos_sq q.2]

private lemma Z1_polarCoord_symm (q : ℝ × ℝ) :
    Z1 (polarCoord.symm q) = q.1 ^ 2 := by
  unfold Z1
  exact polarCoord_symm_Z1_sq q

private lemma pairDensity_polarCoord_symm (q : ℝ × ℝ) :
    pairDensity (polarCoord.symm q) =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(q.1 ^ 2) / 2)) := by
  unfold pairDensity
  rw [polarCoord_symm_Z1_sq]

private lemma square_image_Ioi :
    (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact sq_pos_of_pos hr
  · intro hs
    refine ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, ?_⟩
    exact Real.sq_sqrt hs.le

private lemma polar_Z1_integral (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ p : ℝ × ℝ, ((Z1 ⁻¹' T).indicator pairDensity) p
      = ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0 := by
  classical
  let F : ℝ × ℝ → ℝ≥0∞ := (Z1 ⁻¹' T).indicator pairDensity
  have hFmeas : Measurable F := by
    exact pairDensity_measurable.indicator (hT.preimage measurable_Z1)
  have hFcomp_meas : Measurable (fun q : ℝ × ℝ => F (polarCoord.symm q)) :=
    hFmeas.comp continuous_polarCoord_symm.measurable
  have hGmeas : AEMeasurable
      (fun q : ℝ × ℝ => ENNReal.ofReal q.1 • F (polarCoord.symm q))
      ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul hFcomp_meas).aemeasurable
  calc ∫⁻ p : ℝ × ℝ, F p
      = ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • F (polarCoord.symm q) := by
          exact (lintegral_comp_polarCoord_symm F).symm
    _ = ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal q.1 • F (polarCoord.symm q) := by
          rw [polarCoord_target]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • F (polarCoord.symm (r, θ)) := by
          have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume :=
            Measure.volume_eq_prod ℝ ℝ
          rw [hvol]
          rw [setLIntegral_prod]
          exact hGmeas
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * (if r ^ 2 ∈ T then
            ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)) else 0) := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro r hr
          refine setLIntegral_congr_fun measurableSet_Ioo ?_
          intro θ hθ
          change ENNReal.ofReal r * F (polarCoord.symm (r, θ)) =
            ENNReal.ofReal r * (if r ^ 2 ∈ T then
              ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)) else 0)
          have hsymm : Z1 (polarCoord.symm (r, θ)) = r ^ 2 := Z1_polarCoord_symm (r, θ)
          have hden : pairDensity (polarCoord.symm (r, θ)) =
              ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)) :=
            pairDensity_polarCoord_symm (r, θ)
          congr 1
          unfold F
          by_cases hrT : r ^ 2 ∈ T
          · have hpre : polarCoord.symm (r, θ) ∈ Z1 ⁻¹' T := by
              simp only [Set.mem_preimage, hsymm]
              exact hrT
            rw [Set.indicator_of_mem hpre, if_pos hrT, hden]
          · have hpre : polarCoord.symm (r, θ) ∉ Z1 ⁻¹' T := by
              simp only [Set.mem_preimage, hsymm]
              exact hrT
            rw [Set.indicator_of_notMem hpre, if_neg hrT]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ),
          if r ^ 2 ∈ T then ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro r hr
          dsimp only
          have hrpos : 0 < r := hr
          have hconst : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r * (if r ^ 2 ∈ T then
                ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)) else 0) =
              ENNReal.ofReal r * (if r ^ 2 ∈ T then
                ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)) else 0) *
                volume (Set.Ioo (-Real.pi) Real.pi) := by
            rw [setLIntegral_const]
          rw [hconst, Real.volume_Ioo]
          have hlength : Real.pi - -Real.pi = 2 * Real.pi := by ring
          rw [hlength]
          by_cases hrT : r ^ 2 ∈ T
          · rw [if_pos hrT, if_pos hrT, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [Real.pi_ne_zero]
          · rw [if_neg hrT, if_neg hrT]
            simp
    _ = ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0 := by
          classical
          let G : ℝ → ℝ≥0∞ := fun r =>
            if r ^ 2 ∈ T then ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) else 0
          let u : ℝ → ℝ≥0∞ := fun s =>
            if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0
          have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
              HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Set.Ioi (0 : ℝ)) r := by
            intro r hr
            have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
              simpa using hasDerivAt_pow 2 r
            exact hd.hasDerivWithinAt
          have hmono : MonotoneOn (fun r : ℝ => r ^ 2) (Set.Ioi (0 : ℝ)) := by
            intro a ha b hb hab
            exact pow_le_pow_left₀ ha.le hab 2
          have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
            measurableSet_Ioi hderiv hmono u
          rw [square_image_Ioi] at hchg
          calc ∫⁻ r in Set.Ioi (0 : ℝ), G r
              = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * u (r ^ 2) := by
                refine setLIntegral_congr_fun measurableSet_Ioi ?_
                intro r hr
                have hrpos : 0 < r := hr
                change (if r ^ 2 ∈ T then ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) else 0) =
                  ENNReal.ofReal (2 * r) *
                    (if r ^ 2 ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-(r ^ 2) / 2)) else 0)
                by_cases hrT : r ^ 2 ∈ T
                · rw [if_pos hrT, if_pos hrT, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  field_simp [hrpos.ne']
                · rw [if_neg hrT, if_neg hrT, mul_zero]
            _ = ∫⁻ s in Set.Ioi (0 : ℝ), u s := hchg.symm
            _ = ∫⁻ s in Set.Ioi (0 : ℝ),
                if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0 := rfl

private lemma gammaPDF_one_rate_half_eq (s : ℝ) (hs : 0 < s) :
    ProbabilityTheory.gammaPDF (1 : ℝ) (1 / 2) s =
      ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) := by
  rw [ProbabilityTheory.gammaPDF_of_nonneg hs.le]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  simp only [Real.Gamma_one, Real.rpow_one, Real.rpow_sub hs, Real.rpow_zero,
    div_one, mul_one, sub_self]
  ring_nf

private lemma gammaPDF_measurable :
    Measurable (ProbabilityTheory.gammaPDF (1 : ℝ) (1 / 2)) := by
  unfold ProbabilityTheory.gammaPDF
  exact ENNReal.measurable_ofReal.comp
    (ProbabilityTheory.measurable_gammaPDFReal 1 (1 / 2))

private lemma gammaPDF_integral_T_eq (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ s : ℝ in T, ProbabilityTheory.gammaPDF (1 : ℝ) (1 / 2) s
      = ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0 := by
  let g : ℝ → ℝ≥0∞ := ProbabilityTheory.gammaPDF (1 : ℝ) (1 / 2)
  have hg : Measurable g := gammaPDF_measurable
  have hsplit : (∫⁻ s in Set.Ioi (0 : ℝ), T.indicator g s) +
      (∫⁻ s in (Set.Ioi (0 : ℝ))ᶜ, T.indicator g s) = ∫⁻ s : ℝ, T.indicator g s :=
    lintegral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ)) (T.indicator g) measurableSet_Ioi
  have hzero : ∫⁻ s in Set.Iic (0 : ℝ), T.indicator g s = 0 := by
    rw [setLIntegral_indicator hT g]
    rw [setLIntegral_eq_zero_iff (hT.inter measurableSet_Iic) hg]
    filter_upwards [Measure.ae_ne (μ := volume) (0 : ℝ)] with x hxne hxmem
    have hxlt : x < 0 := lt_of_le_of_ne hxmem.2 hxne
    exact ProbabilityTheory.gammaPDF_of_neg hxlt
  calc ∫⁻ s : ℝ in T, g s
      = ∫⁻ s : ℝ, T.indicator g s := (lintegral_indicator hT g).symm
    _ = (∫⁻ s in Set.Ioi (0 : ℝ), T.indicator g s) +
          (∫⁻ s in (Set.Ioi (0 : ℝ))ᶜ, T.indicator g s) := hsplit.symm
    _ = ∫⁻ s in Set.Ioi (0 : ℝ), T.indicator g s := by
          rw [Set.compl_Ioi, hzero]
          simp
    _ = ∫⁻ s in Set.Ioi (0 : ℝ),
          if s ∈ T then ENNReal.ofReal ((1 / 2) * Real.exp (-s / 2)) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro s hs
          have hspos : 0 < s := hs
          simp only [Set.indicator_apply]
          by_cases hmem : s ∈ T
          · rw [if_pos hmem, if_pos hmem]
            change ProbabilityTheory.gammaPDF (1 : ℝ) (1 / 2) s = _
            exact gammaPDF_one_rate_half_eq s hspos
          · rw [if_neg hmem, if_neg hmem]

private lemma Z1_map_eq_chiSq : Measure.map Z1 normalPair = chiSqMeasure 2 := by
  apply Measure.ext
  intro T hT
  classical
  rw [Measure.map_apply measurable_Z1 hT]
  rw [normalPair_eq_withDensity]
  rw [withDensity_apply pairDensity (hT.preimage measurable_Z1)]
  rw [← lintegral_indicator (hT.preimage measurable_Z1) pairDensity]
  change ∫⁻ p : ℝ × ℝ, (Z1 ⁻¹' T).indicator pairDensity p =
    chiSqMeasure 2 T
  rw [polar_Z1_integral T hT]
  have hchi : chiSqMeasure 2 = ProbabilityTheory.gammaMeasure (1 : ℝ) (1 / 2) := by
    unfold chiSqMeasure
    norm_num
  rw [hchi]
  unfold ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ hT]
  exact (gammaPDF_integral_T_eq T hT).symm

private lemma normalPair_isProbability : IsProbabilityMeasure normalPair := by
  unfold normalPair stdNormal
  infer_instance

private lemma Z2_map_eq_gaussian : Measure.map Z2 normalPair = ProbabilityTheory.gaussianReal 0 2 := by
  haveI hstdProb : IsProbabilityMeasure stdNormal := by
    unfold stdNormal
    infer_instance
  haveI hstdS : SFinite stdNormal := inferInstance
  haveI : IsProbabilityMeasure normalPair := normalPair_isProbability
  have hindep : (fun p : ℝ × ℝ => p.1) ⟂ᵢ[normalPair] (fun p => p.2) := by
    unfold normalPair stdNormal
    simpa using ProbabilityTheory.indepFun_prod (μ := ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0))
      (ν := ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0))
      (measurable_id : Measurable (id : ℝ → ℝ))
      (measurable_id : Measurable (id : ℝ → ℝ))
  have hconv := hindep.map_add_eq_map_conv_map
    (f := fun p : ℝ × ℝ => p.1) (g := fun p : ℝ × ℝ => p.2)
    measurable_fst measurable_snd
  have hfun : ((fun p : ℝ × ℝ => p.1) + (fun p : ℝ × ℝ => p.2)) =
      (fun p : ℝ × ℝ => p.1 + p.2) := by
    funext p
    rfl
  rw [hfun] at hconv
  have hfst : Measure.map (fun p : ℝ × ℝ => p.1) normalPair = stdNormal := by
    unfold normalPair
    rw [Measure.map_fst_prod]
    rw [measure_univ, one_smul]
  have hsnd : Measure.map (fun p : ℝ × ℝ => p.2) normalPair = stdNormal := by
    unfold normalPair
    rw [Measure.map_snd_prod]
    rw [measure_univ, one_smul]
  rw [hfst, hsnd] at hconv
  have hstdconv : stdNormal ∗ stdNormal = ProbabilityTheory.gaussianReal (0 : ℝ) (2 : ℝ≥0) := by
    unfold stdNormal
    have h := ProbabilityTheory.gaussianReal_conv_gaussianReal
      (m₁ := (0 : ℝ)) (m₂ := (0 : ℝ)) (v₁ := (1 : ℝ≥0)) (v₂ := (1 : ℝ≥0))
    convert h using 2
    · norm_num
    · norm_num
  change Measure.map (fun p : ℝ × ℝ => p.1 + p.2) normalPair =
    ProbabilityTheory.gaussianReal 0 2
  rw [hconv, hstdconv]

private lemma abs_Z3_le_sqrt_two (p : ℝ × ℝ) : |Z3 p| ≤ Real.sqrt 2 := by
  unfold Z3 Z1
  by_cases hsum : p.1 ^ 2 + p.2 ^ 2 = 0
  · have h1sq : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2sq : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h1 : p.1 = 0 := sq_eq_zero_iff.mp h1sq
    have h2 : p.2 = 0 := sq_eq_zero_iff.mp h2sq
    simp [h1, h2, Real.sqrt_nonneg]
  · have hsumpos : 0 < p.1 ^ 2 + p.2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    have hdpos : 0 < Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2) := by
      apply Real.sqrt_pos.mpr
      positivity
    have hsqrtmul : Real.sqrt 2 * Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2) =
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      calc Real.sqrt 2 * Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2)
          = Real.sqrt (2 * ((p.1 ^ 2 + p.2 ^ 2) / 2)) :=
              (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _).symm
        _ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
              congr 1
              ring
    have hle : |p.1| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs p.1]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
    calc |p.1 / Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2)|
        = |p.1| / Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2) := by
            rw [abs_div, abs_of_pos hdpos]
      _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2) := by
            exact div_le_div_of_nonneg_right hle hdpos.le
      _ = Real.sqrt 2 := by
            rw [← hsqrtmul]
            field_simp [hdpos.ne']

private lemma Z3_preimage_Ioi_empty :
    Z3 ⁻¹' Set.Ioi (Real.sqrt 2) = ∅ := by
  ext p
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
  intro hp
  have hbound : |Z3 p| ≤ Real.sqrt 2 := abs_Z3_le_sqrt_two p
  have hle : Z3 p ≤ |Z3 p| := le_abs_self (Z3 p)
  linarith

private lemma t2PDF_pos (x : ℝ) : 0 < t2PDF x := by
  unfold t2PDF
  have hbase : 0 < 1 + x ^ 2 / 2 := by positivity
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hconst : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  exact mul_pos hconst (Real.rpow_pos_of_pos hbase (-(3 / 2 : ℝ)))

private lemma continuous_t2pow :
    Continuous (fun x : ℝ => Real.rpow (1 + x ^ 2 / 2) (-(3 / 2 : ℝ))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hbase_cont : ContinuousAt (fun y : ℝ => 1 + y ^ 2 / 2) x := by fun_prop
  exact hbase_cont.rpow_const (Or.inl (by positivity : 1 + x ^ 2 / 2 ≠ 0))

private lemma t2Density_measurable :
    Measurable (fun x : ℝ => ENNReal.ofReal (t2PDF x)) := by
  unfold t2PDF
  have hpow_meas : Measurable (fun x : ℝ => Real.rpow (1 + x ^ 2 / 2) (-(3 / 2 : ℝ))) :=
    continuous_t2pow.measurable
  have hreal : Measurable (fun x : ℝ => t2PDF x) := by
    unfold t2PDF
    exact hpow_meas.const_mul _
  exact ENNReal.measurable_ofReal.comp hreal

private lemma volume_absolutelyContinuous_t2 :
    volume ≪ t2Measure := by
  unfold t2Measure
  refine MeasureTheory.withDensity_absolutelyContinuous' ?_ ?_
  · exact t2Density_measurable.aemeasurable
  · filter_upwards with x
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (t2PDF_pos x))

private lemma t2Measure_Ioi_sqrt_two_pos :
    0 < t2Measure (Set.Ioi (Real.sqrt 2)) := by
  haveI : Measure.IsOpenPosMeasure (volume : Measure ℝ) := inferInstance
  haveI : Measure.IsOpenPosMeasure t2Measure :=
    Measure.AbsolutelyContinuous.isOpenPosMeasure volume_absolutelyContinuous_t2
  exact (isOpen_Ioi.measure_pos_iff t2Measure).mpr
    ⟨Real.sqrt 2 + 1, lt_add_one (Real.sqrt 2)⟩

private lemma Z3_map_ne_t2 :
    Measure.map Z3 normalPair ≠ t2Measure := by
  intro hEq
  have hL : (Measure.map Z3 normalPair) (Set.Ioi (Real.sqrt 2)) = 0 := by
    rw [Measure.map_apply measurable_Z3 measurableSet_Ioi, Z3_preimage_Ioi_empty, measure_empty]
  have hR : t2Measure (Set.Ioi (Real.sqrt 2)) = 0 := by
    rw [← hEq]
    exact hL
  have hpos : 0 < t2Measure (Set.Ioi (Real.sqrt 2)) := t2Measure_Ioi_sqrt_two_pos
  exact (ne_of_gt hpos) hR

private noncomputable def halfSquareDensity (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * Real.sqrt (2 * Real.pi))) * (Real.sqrt y)⁻¹ * Real.exp (-y / 2))

private lemma halfSquareDensity_add_self (y : ℝ) (hy : 0 < y) :
    halfSquareDensity y + halfSquareDensity y =
      ProbabilityTheory.gammaPDF (1 / 2) (1 / 2) y := by
  unfold halfSquareDensity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ProbabilityTheory.gammaPDF_of_nonneg hy.le]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtppos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtypos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hhalf : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [← Real.sqrt_eq_rpow]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]
  have hyrpow : y ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt y)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    rw [Real.rpow_neg hy.le]
    rw [Real.sqrt_eq_rpow]
  rw [Real.Gamma_one_half_eq, hhalf, hyrpow]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : (1 / (2 * Real.sqrt (2 * Real.pi))) * (Real.sqrt y)⁻¹ * Real.exp (-y / 2) +
      (1 / (2 * Real.sqrt (2 * Real.pi))) * (Real.sqrt y)⁻¹ * Real.exp (-y / 2)
      = (1 / Real.sqrt 2) / Real.sqrt Real.pi *
        (Real.sqrt y)⁻¹ * Real.exp (-((1 / 2) * y)) := by
    rw [hsqrt2pi]
    field_simp [hsqrtpos.ne', hsqrtppos.ne', hsqrtypos.ne']
    ring_nf
  rw [hsum]

private lemma halfSquareDensity_measurable : Measurable halfSquareDensity := by
  unfold halfSquareDensity
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

private lemma branch_factor_eq (y : ℝ) (hy : 0 < y) :
    ENNReal.ofReal ((1 / (2 * Real.sqrt y)) *
      ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-y / 2))) =
      halfSquareDensity y := by
  unfold halfSquareDensity
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hsqrty : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  field_simp [hsqrty, hsqrt2pi]

private lemma negSqrt_image_Ioi :
    (fun y : ℝ => -Real.sqrt y) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    exact show -Real.sqrt y < 0 by linarith
  · intro hx
    refine ⟨x ^ 2, ?_, ?_⟩
    · exact sq_pos_of_ne_zero (ne_of_lt hx)
    · change -Real.sqrt (x ^ 2) = x
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hx]
      ring

private lemma sqrt_image_Ioi :
    (fun y : ℝ => Real.sqrt y) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Real.sqrt_pos.mpr hy
  · intro hx
    refine ⟨x ^ 2, ?_, ?_⟩
    · exact sq_pos_of_ne_zero (ne_of_gt hx)
    · exact Real.sqrt_sq hx.le

private lemma branch_neg_square_lintegral (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ x in Set.Iio (0 : ℝ),
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator
        (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0)) x
      = ∫⁻ y in Set.Ioi (0 : ℝ),
          if y ∈ T then halfSquareDensity y else 0 := by
  classical
  let U : ℝ → ℝ≥0∞ :=
    ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator
      (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0))
  let f' : ℝ → ℝ := fun y => -(1 / (2 * Real.sqrt y))
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => -Real.sqrt y) (f' y) (Set.Ioi (0 : ℝ)) y := by
    intro y hy
    have hypos : 0 < y := hy
    have hd : HasDerivAt (fun z : ℝ => -Real.sqrt z) (-(1 / (2 * Real.sqrt y))) y := by
      have h := Real.hasDerivAt_sqrt (x := y) (by linarith : y ≠ 0)
      exact h.neg
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun y : ℝ => -Real.sqrt y) (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have hsqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    linarith
  calc ∫⁻ x in Set.Iio (0 : ℝ), U x
      = ∫⁻ x in (fun y : ℝ => -Real.sqrt y) '' Set.Ioi (0 : ℝ), U x := by
          rw [negSqrt_image_Ioi]
    _ = ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (-f' y) * U (-Real.sqrt y) := by
          rw [lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
            measurableSet_Ioi hderiv hanti U]
    _ = ∫⁻ y in Set.Ioi (0 : ℝ),
          if y ∈ T then halfSquareDensity y else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro y hy
          have hypos : 0 < y := hy
          have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
          have hsq : (-Real.sqrt y) ^ 2 = y := by
            rw [neg_sq, Real.sq_sqrt hypos.le]
          have hmem : (-Real.sqrt y) ∈ (fun x : ℝ => x ^ 2) ⁻¹' T ↔ y ∈ T := by
            simp only [Set.mem_preimage, hsq]
          have hU : U (-Real.sqrt y) =
              if y ∈ T then
                ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) (-Real.sqrt y)
              else 0 := by
            unfold U
            by_cases hyT : y ∈ T
            · have hpre : (-Real.sqrt y) ∈ (fun x : ℝ => x ^ 2) ⁻¹' T := hmem.mpr hyT
              rw [Set.indicator_of_mem hpre, if_pos hyT]
            · have hpre : (-Real.sqrt y) ∉ (fun x : ℝ => x ^ 2) ⁻¹' T :=
                fun h => hyT (hmem.mp h)
              rw [Set.indicator_of_notMem hpre, if_neg hyT]
          have hneg : -f' y = 1 / (2 * Real.sqrt y) := by
            unfold f'
            ring
          change ENNReal.ofReal (-f' y) * U (-Real.sqrt y) =
            (if y ∈ T then halfSquareDensity y else 0)
          rw [hneg, hU]
          by_cases hyT : y ∈ T
          · rw [if_pos hyT, if_pos hyT]
            rw [gaussianPDF_zero_one (-Real.sqrt y), hsq]
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.sqrt y))]
            exact branch_factor_eq y hypos
          · rw [if_neg hyT, if_neg hyT, mul_zero]

private lemma branch_pos_square_lintegral (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ x in Set.Ioi (0 : ℝ),
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator
        (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0)) x
      = ∫⁻ y in Set.Ioi (0 : ℝ),
          if y ∈ T then halfSquareDensity y else 0 := by
  classical
  let U : ℝ → ℝ≥0∞ :=
    ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator
      (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0))
  let f' : ℝ → ℝ := fun y => 1 / (2 * Real.sqrt y)
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => Real.sqrt y) (f' y) (Set.Ioi (0 : ℝ)) y := by
    intro y hy
    have hypos : 0 < y := hy
    have hd : HasDerivAt (fun z : ℝ => Real.sqrt z) (1 / (2 * Real.sqrt y)) y :=
      Real.hasDerivAt_sqrt (x := y) (by linarith : y ≠ 0)
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun y : ℝ => Real.sqrt y) (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    exact Real.sqrt_le_sqrt hab
  calc ∫⁻ x in Set.Ioi (0 : ℝ), U x
      = ∫⁻ x in (fun y : ℝ => Real.sqrt y) '' Set.Ioi (0 : ℝ), U x := by
          rw [sqrt_image_Ioi]
    _ = ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (f' y) * U (Real.sqrt y) := by
          rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
            measurableSet_Ioi hderiv hmono U]
    _ = ∫⁻ y in Set.Ioi (0 : ℝ),
          if y ∈ T then halfSquareDensity y else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro y hy
          have hypos : 0 < y := hy
          have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
          have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hypos.le
          have hmem : (Real.sqrt y) ∈ (fun x : ℝ => x ^ 2) ⁻¹' T ↔ y ∈ T := by
            simp only [Set.mem_preimage, hsq]
          have hU : U (Real.sqrt y) =
              if y ∈ T then
                ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) (Real.sqrt y)
              else 0 := by
            unfold U
            by_cases hyT : y ∈ T
            · have hpre : (Real.sqrt y) ∈ (fun x : ℝ => x ^ 2) ⁻¹' T := hmem.mpr hyT
              rw [Set.indicator_of_mem hpre, if_pos hyT]
            · have hpre : (Real.sqrt y) ∉ (fun x : ℝ => x ^ 2) ⁻¹' T :=
                fun h => hyT (hmem.mp h)
              rw [Set.indicator_of_notMem hpre, if_neg hyT]
          change ENNReal.ofReal (f' y) * U (Real.sqrt y) =
            (if y ∈ T then halfSquareDensity y else 0)
          rw [hU]
          by_cases hyT : y ∈ T
          · rw [if_pos hyT, if_pos hyT]
            change ENNReal.ofReal (1 / (2 * Real.sqrt y)) *
              ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0) (Real.sqrt y) =
              halfSquareDensity y
            rw [gaussianPDF_zero_one (Real.sqrt y), hsq]
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.sqrt y))]
            exact branch_factor_eq y hypos
          · rw [if_neg hyT, if_neg hyT, mul_zero]

private lemma setLIntegral_eq_Ioi_indicator (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hneg : ∀ᵐ x ∂volume, x ∈ Set.Iic (0 : ℝ) → g x = 0) :
    ∫⁻ x : ℝ in T, g x
      = ∫⁻ x : ℝ in Set.Ioi (0 : ℝ), if x ∈ T then g x else 0 := by
  have hsplit : (∫⁻ x in Set.Ioi (0 : ℝ), T.indicator g x) +
      (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, T.indicator g x) = ∫⁻ x : ℝ, T.indicator g x :=
    lintegral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ))
      (T.indicator g) measurableSet_Ioi
  have hzeroint : ∫⁻ x in Set.Iic (0 : ℝ), T.indicator g x = 0 := by
    rw [setLIntegral_indicator hT g]
    rw [setLIntegral_eq_zero_iff (hT.inter measurableSet_Iic) hg]
    filter_upwards [hneg] with x hx hxmem
    exact hx hxmem.2
  calc ∫⁻ x : ℝ in T, g x
      = ∫⁻ x : ℝ, T.indicator g x := (lintegral_indicator hT g).symm
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), T.indicator g x) +
          (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, T.indicator g x) := hsplit.symm
    _ = ∫⁻ x in Set.Ioi (0 : ℝ), T.indicator g x := by
          rw [Set.compl_Ioi, hzeroint]
          simp
    _ = ∫⁻ x in Set.Ioi (0 : ℝ), if x ∈ T then g x else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro x hx
          simp only [Set.indicator_apply]

private lemma gammaPDF_half_half_measurable :
    Measurable (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)) := by
  unfold ProbabilityTheory.gammaPDF
  exact ENNReal.measurable_ofReal.comp
    (ProbabilityTheory.measurable_gammaPDFReal (1 / 2) (1 / 2))

private lemma gammaPDF_half_half_integral_T_eq (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ x : ℝ in T, ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) x
      = ∫⁻ x : ℝ in Set.Ioi (0 : ℝ),
          if x ∈ T then ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) x else 0 := by
  apply setLIntegral_eq_Ioi_indicator T hT
    (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)) gammaPDF_half_half_measurable
  filter_upwards [Measure.ae_ne (μ := volume) (0 : ℝ)] with x hxne hxmem
  have hxlt : x < 0 := lt_of_le_of_ne hxmem hxne
  exact ProbabilityTheory.gammaPDF_of_neg hxlt

private lemma square_map_stdNormal :
    Measure.map (fun x : ℝ => x ^ 2) stdNormal =
      ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  apply Measure.ext
  intro T hT
  classical
  let g : ℝ → ℝ≥0∞ := ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : ℝ≥0)
  let U : ℝ → ℝ≥0∞ := ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator g
  have hTpre : MeasurableSet ((fun x : ℝ => x ^ 2) ⁻¹' T) :=
    hT.preimage (by fun_prop : Measurable fun x : ℝ => x ^ 2)
  have hUmeas : Measurable U := by
    exact measurable_gaussianPDF_zero_one.indicator hTpre
  have hcompMeas : Measurable (T.indicator (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ))) :=
    gammaPDF_half_half_measurable.indicator hT
  have hHmeas : Measurable
      (fun y : ℝ => if y ∈ T then halfSquareDensity y else 0) := by
    convert halfSquareDensity_measurable.indicator hT using 1
    ext y
    simp only [Set.indicator_apply]
  have hsplit : (∫⁻ x in Set.Iio (0 : ℝ), U x) +
      (∫⁻ x in (Set.Iio (0 : ℝ))ᶜ, U x) = ∫⁻ x : ℝ, U x :=
    lintegral_add_compl (μ := volume) (s := Set.Iio (0 : ℝ)) U measurableSet_Iio
  have hIciToIoi : ∫⁻ x in (Set.Iio (0 : ℝ))ᶜ, U x =
      ∫⁻ x in Set.Ioi (0 : ℝ), U x := by
    rw [Set.compl_Iio]
    exact setLIntegral_congr (μ := volume) (f := U) Ioi_ae_eq_Ici.symm
  have hcomb : (∫⁻ y in Set.Ioi (0 : ℝ),
        if y ∈ T then halfSquareDensity y else 0) +
      (∫⁻ y in Set.Ioi (0 : ℝ),
        if y ∈ T then halfSquareDensity y else 0)
      = ∫⁻ y in Set.Ioi (0 : ℝ),
          if y ∈ T then ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) y else 0 := by
    rw [← lintegral_add_left hHmeas]
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro y hy
    dsimp only
    have hypos : 0 < y := hy
    by_cases hyT : y ∈ T
    · simpa [if_pos hyT] using halfSquareDensity_add_self y hypos
    · simp [if_neg hyT]
  have hleft : ∫⁻ x : ℝ, U x =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        if y ∈ T then ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) y else 0 := by
    calc ∫⁻ x : ℝ, U x
        = (∫⁻ x in Set.Iio (0 : ℝ), U x) +
            (∫⁻ x in (Set.Iio (0 : ℝ))ᶜ, U x) := hsplit.symm
      _ = (∫⁻ x in Set.Iio (0 : ℝ), U x) +
            (∫⁻ x in Set.Ioi (0 : ℝ), U x) := by rw [hIciToIoi]
      _ = (∫⁻ y in Set.Ioi (0 : ℝ),
              if y ∈ T then halfSquareDensity y else 0) +
            (∫⁻ y in Set.Ioi (0 : ℝ),
              if y ∈ T then halfSquareDensity y else 0) := by
            rw [branch_neg_square_lintegral T hT, branch_pos_square_lintegral T hT]
      _ = ∫⁻ y in Set.Ioi (0 : ℝ),
            if y ∈ T then ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) y else 0 := hcomb
  rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x ^ 2) hT]
  rw [stdNormal_eq_withDensity]
  rw [withDensity_apply g hTpre]
  change ∫⁻ x in (fun x : ℝ => x ^ 2) ⁻¹' T, g x = _
  rw [← lintegral_indicator hTpre g]
  change ∫⁻ x : ℝ, U x = _
  rw [hleft]
  unfold ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ hT]
  exact (gammaPDF_half_half_integral_T_eq T hT).symm

private lemma gammaPDF_half_half_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact ProbabilityTheory.gammaPDF_of_neg hlt
  · subst x
    rw [ProbabilityTheory.gammaPDF_of_nonneg le_rfl]
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) - 1 ≠ 0)]
    rw [mul_zero]
    simp

private lemma gammaPDF_half_half_eq_of_pos (x : ℝ) (hx : 0 < x) :
    ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) x =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt x)⁻¹ * Real.exp (-x / 2)) := by
  rw [ProbabilityTheory.gammaPDF_of_nonneg hx.le]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hhalf : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [← Real.sqrt_eq_rpow]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]
  have hyrpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    rw [Real.rpow_neg hx.le]
    rw [Real.sqrt_eq_rpow]
  rw [Real.Gamma_one_half_eq, hhalf, hyrpow]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt2pi]
  field_simp [hsqrt2.ne', hsqrtpi.ne']

private lemma ratio_b_pointwise (t b : ℝ) (ht : 0 < t) (hb : 0 < b) :
    ENNReal.ofReal b *
      (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
        ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
      = ENNReal.ofReal
          ((1 / (2 * Real.pi * Real.sqrt t)) * Real.exp (-((t + 1) * b / 2))) := by
  have htb : 0 < t * b := mul_pos ht hb
  rw [gammaPDF_half_half_eq_of_pos (t * b) htb,
    gammaPDF_half_half_eq_of_pos b hb]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ b)]
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ b * ((1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (t * b))⁻¹ *
      Real.exp (-(t * b) / 2)))]
  congr 1
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrtbpos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_mul : Real.sqrt (t * b) = Real.sqrt t * Real.sqrt b := by
    rw [Real.sqrt_mul ht.le]
  have hsqrtsq : Real.sqrt b * Real.sqrt b = b := by
    rw [Real.mul_self_sqrt hb.le]
  rw [hsqrt_mul]
  have hsqrtsq' : Real.sqrt t * Real.sqrt b * Real.sqrt b = Real.sqrt t * b := by
    rw [mul_assoc, hsqrtsq]
  have hsqrtprod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
    rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  calc
    b * ((1 / Real.sqrt (2 * Real.pi)) *
          (Real.sqrt t * Real.sqrt b)⁻¹ * Real.exp (-(t * b) / 2)) *
        ((1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt b)⁻¹ * Real.exp (-b / 2))
      = b *
          ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
          (((Real.sqrt t * Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹)) *
          (Real.exp (-(t * b) / 2) * Real.exp (-b / 2)) := by
            ring
    _ = b * (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          ((Real.sqrt t * Real.sqrt b * Real.sqrt b)⁻¹) *
          Real.exp (-(t * b) / 2 + -b / 2) := by
            rw [← Real.exp_add]
            have hinv : (Real.sqrt t * Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹ =
                (Real.sqrt t * Real.sqrt b * Real.sqrt b)⁻¹ := by
              rw [mul_inv]
              ring
            rw [hinv]
            have hinv2 : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) =
                1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
              field_simp
            rw [hinv2]
    _ = b * (1 / (2 * Real.pi)) * (Real.sqrt t * b)⁻¹ *
          Real.exp (-(t * b) / 2 + -b / 2) := by
            rw [hsqrtsq']
            rw [hsqrtprod]
    _ = b * (1 / (2 * Real.pi)) * (1 / (Real.sqrt t * b)) *
          Real.exp (-(t * b) / 2 + -b / 2) := by
            rw [inv_eq_one_div]
    _ = (1 / (2 * Real.pi * Real.sqrt t)) *
          Real.exp (-((t + 1) * b / 2)) := by
            field_simp [ht.ne', hb.ne', hsqrtpos.ne']
            ring_nf

private lemma ratio_b_integral (t : ℝ) (ht : 0 < t) :
    ∫⁻ b in Set.Ioi (0 : ℝ),
      ENNReal.ofReal b *
        (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
          ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
      = ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) := by
  classical
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt t)
  let a : ℝ := -((t + 1) / 2)
  let h : ℝ → ℝ := fun b => c * Real.exp (a * b)
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hac : a < 0 := by
    unfold a
    nlinarith
  have hpoint : ∀ b ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal b *
        (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
          ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
        = ENNReal.ofReal (h b) := by
    intro b hb
    have hbpos : 0 < b := hb
    rw [ratio_b_pointwise t b ht hbpos]
    unfold h c a
    congr 1
    ring_nf
  have hcongr : ∫⁻ b in Set.Ioi (0 : ℝ),
      ENNReal.ofReal b *
        (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
          ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
      = ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (h b) := by
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro b hb
    exact hpoint b hb
  have hint : Integrable h (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hexp : Integrable (fun b : ℝ => Real.exp (a * b))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi hac 0
    have hc := Integrable.const_mul hexp c
    simpa [h] using hc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] h := by
    filter_upwards with b
    unfold h c
    positivity
  have hlin : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (h b)
      = ENNReal.ofReal (∫ b in Set.Ioi (0 : ℝ), h b) := by
    exact (ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) hint hnn).symm
  have hreal : ∫ b in Set.Ioi (0 : ℝ), h b =
      1 / (Real.pi * Real.sqrt t * (1 + t)) := by
    unfold h c a
    rw [integral_const_mul]
    rw [integral_exp_mul_Ioi (by nlinarith : (-((t + 1) / 2) : ℝ) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    have ht1 : (0 : ℝ) < 1 + t := by linarith
    field_simp [ht.ne', hsqrtpos.ne', ht1.ne']
    ring
  calc ∫⁻ b in Set.Ioi (0 : ℝ),
        ENNReal.ofReal b *
          (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
            ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
      = ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (h b) := hcongr
    _ = ENNReal.ofReal (∫ b in Set.Ioi (0 : ℝ), h b) := hlin
    _ = ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) := by rw [hreal]

private lemma mul_right_image_Ioi (b : ℝ) (hb : 0 < b) :
    (fun t : ℝ => t * b) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos ht hb
  · intro hx
    refine ⟨x / b, ?_, ?_⟩
    · exact div_pos hx hb
    · field_simp [hb.ne']

private lemma inner_ratio_change (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] (b : ℝ) (hb : 0 < b) :
    ∫⁻ a in Set.Ioi (0 : ℝ),
      (if a / b ∈ T then
        ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) a *
          ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b else 0)
      = ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then
            ENNReal.ofReal b *
              (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
                ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
          else 0 := by
  classical
  let g := ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)
  let U : ℝ → ℝ≥0∞ := fun a => if a / b ∈ T then g a * g b else 0
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => t * b) b (Set.Ioi (0 : ℝ)) t := by
    intro t ht
    have hd : HasDerivAt (fun t : ℝ => t * b) b t := by
      simpa using (hasDerivAt_id t).mul_const b
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun t : ℝ => t * b) (Set.Ioi (0 : ℝ)) := by
    intro a ha c hc hac
    exact mul_le_mul_of_nonneg_right hac hb.le
  calc ∫⁻ a in Set.Ioi (0 : ℝ), U a
      = ∫⁻ a in (fun t : ℝ => t * b) '' Set.Ioi (0 : ℝ), U a := by
          rw [mul_right_image_Ioi b hb]
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal b * U (t * b) := by
          rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
            measurableSet_Ioi hderiv hmono U]
    _ = ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then
            ENNReal.ofReal b *
              (ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) (t * b) *
                ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) b)
          else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          have htpos : 0 < t := ht
          have hdiv : (t * b) / b = t := by field_simp [hb.ne']
          have hU : U (t * b) = if t ∈ T then g (t * b) * g b else 0 := by
            unfold U
            rw [hdiv]
          change ENNReal.ofReal b * U (t * b) = _
          rw [hU]
          by_cases htT : t ∈ T
          · simp only [if_pos htT]
            -- need handle if pattern
            rfl
          · simp only [if_neg htT, mul_zero]

private lemma ratio_map_apply_eq (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    (Measure.map (fun p : ℝ × ℝ => p.1 / p.2)
      ((ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
        (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)))) T
      = ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then
            ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) else 0 := by
  classical
  let μ : Measure ℝ := ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)
  let g : ℝ → ℝ≥0∞ := ProbabilityTheory.gammaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)
  let R : ℝ × ℝ → ℝ := fun p => p.1 / p.2
  have hRmeas : Measurable R := measurable_fst.div measurable_snd
  let F : ℝ × ℝ → ℝ≥0∞ := (R ⁻¹' T).indicator (fun p => g p.1 * g p.2)
  have hgmeas : Measurable g := gammaPDF_half_half_measurable
  have hFmeas : Measurable F := by
    have hprodmeas : Measurable (fun p : ℝ × ℝ => g p.1 * g p.2) :=
      (hgmeas.comp measurable_fst).mul (hgmeas.comp measurable_snd)
    exact hprodmeas.indicator (hT.preimage hRmeas)
  have hinit : (Measure.map R (μ.prod μ)) T =
      ∫⁻ p : ℝ × ℝ, F p ∂(volume.prod volume) := by
    rw [Measure.map_apply hRmeas hT]
    have hμ : μ = volume.withDensity g := rfl
    rw [hμ]
    rw [MeasureTheory.prod_withDensity hgmeas hgmeas]
    rw [withDensity_apply _ (hT.preimage hRmeas)]
    rw [← lintegral_indicator (hT.preimage hRmeas) (fun p : ℝ × ℝ => g p.1 * g p.2)]
  let P : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hPmeas : MeasurableSet P := measurableSet_Ioi.prod measurableSet_Ioi
  have hPczero : ∫⁻ p in Pᶜ, F p ∂(volume.prod volume) = 0 := by
    rw [setLIntegral_eq_zero_iff hPmeas.compl hFmeas]
    filter_upwards with p hp
    have hnotP : ¬ (0 < p.1 ∧ 0 < p.2) := by
      intro hcon
      apply hp
      simp only [P, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi]
      exact hcon
    have hprod0 : g p.1 * g p.2 = 0 := by
      by_cases h1 : 0 < p.1
      · have h2 : ¬ 0 < p.2 := fun h2 => hnotP ⟨h1, h2⟩
        have hg2 : g p.2 = 0 := by
          unfold g
          exact gammaPDF_half_half_zero_of_nonpos p.2 (le_of_not_gt h2)
        rw [hg2, mul_zero]
      · have hg1 : g p.1 = 0 := by
          unfold g
          exact gammaPDF_half_half_zero_of_nonpos p.1 (le_of_not_gt h1)
        rw [hg1, zero_mul]
    unfold F
    rw [Set.indicator_apply]
    by_cases hpT : p ∈ R ⁻¹' T
    · rw [if_pos hpT, hprod0]
    · rw [if_neg hpT]
  have hrestrict : ∫⁻ p : ℝ × ℝ, F p ∂(volume.prod volume) =
      ∫⁻ p in P, F p ∂(volume.prod volume) := by
    have hsplit : (∫⁻ p in P, F p ∂(volume.prod volume)) +
        (∫⁻ p in Pᶜ, F p ∂(volume.prod volume)) = ∫⁻ p : ℝ × ℝ, F p ∂(volume.prod volume) :=
      lintegral_add_compl (μ := volume.prod volume) (s := P) F hPmeas
    rw [← hsplit, hPczero, add_zero]
  have hFub : ∫⁻ p in P, F p ∂(volume.prod volume) =
      ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ), F (a, b) := by
    exact setLIntegral_prod_symm (μ := volume) (ν := volume) (s := Set.Ioi (0 : ℝ))
      (t := Set.Ioi (0 : ℝ)) F hFmeas.aemeasurable
  let K : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if q.2 ∈ T then
      ENNReal.ofReal q.1 *
        (g (q.2 * q.1) * g q.1)
    else 0
  have hKmeas : Measurable K := by
    have hfun : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal q.1 * (g (q.2 * q.1) * g q.1)) := by
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((hgmeas.comp (measurable_snd.mul measurable_fst)).mul (hgmeas.comp measurable_fst))
    exact hfun.ite (hT.preimage measurable_snd) measurable_const
  have hswap : (∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        if t ∈ T then
          ENNReal.ofReal b *
            (g (t * b) * g b)
        else 0)
      = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
        if t ∈ T then
          ENNReal.ofReal b *
            (g (t * b) * g b)
        else 0 := by
    have h1 : (∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0)
        = ∫⁻ z in P, K z ∂(volume.prod volume) := by
      rw [← setLIntegral_prod (μ := volume) (ν := volume)
        (s := Set.Ioi (0 : ℝ)) (t := Set.Ioi (0 : ℝ)) K hKmeas.aemeasurable]
    have h2 : ∫⁻ z in P, K z ∂(volume.prod volume)
        = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
            if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0 := by
      rw [setLIntegral_prod_symm (μ := volume) (ν := volume)
        (s := Set.Ioi (0 : ℝ)) (t := Set.Ioi (0 : ℝ)) K hKmeas.aemeasurable]
    exact h1.trans h2
  calc (Measure.map R (μ.prod μ)) T
      = ∫⁻ p : ℝ × ℝ, F p ∂(volume.prod volume) := hinit
    _ = ∫⁻ p in P, F p ∂(volume.prod volume) := hrestrict
    _ = ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ), F (a, b) := hFub
    _ = ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ),
          if a / b ∈ T then g a * g b else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro b hb
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro a ha
          unfold F
          simp only [Set.indicator_apply, Set.mem_preimage]
          rfl
    _ = ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro b hb
          exact inner_ratio_change T hT b hb
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
          if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0 := hswap
    _ = ∫⁻ t in Set.Ioi (0 : ℝ),
          if t ∈ T then
            ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          dsimp only
          have htpos : 0 < t := ht
          by_cases htT : t ∈ T
          · have hcongrK : ∫⁻ b in Set.Ioi (0 : ℝ),
                (if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0)
                = ∫⁻ b in Set.Ioi (0 : ℝ),
                    ENNReal.ofReal b * (g (t * b) * g b) := by
              refine setLIntegral_congr_fun measurableSet_Ioi ?_
              intro b hb
              dsimp only
              rw [if_pos htT]
            have hval : ∫⁻ b in Set.Ioi (0 : ℝ),
                ENNReal.ofReal b * (g (t * b) * g b)
                = ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) := by
              dsimp only [g]
              exact ratio_b_integral t htpos
            calc ∫⁻ b in Set.Ioi (0 : ℝ),
                  (if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0)
                = ∫⁻ b in Set.Ioi (0 : ℝ),
                    ENNReal.ofReal b * (g (t * b) * g b) := hcongrK
              _ = ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) := hval
              _ = (if t ∈ T then
                    ENNReal.ofReal (1 / (Real.pi * Real.sqrt t * (1 + t))) else 0) := by
                    rw [if_pos htT]
          · have hzeroK : ∫⁻ b in Set.Ioi (0 : ℝ),
                (if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0) = 0 := by
              have : ∀ b, (if t ∈ T then ENNReal.ofReal b * (g (t * b) * g b) else 0) = 0 := by
                intro b
                rw [if_neg htT]
              rw [lintegral_congr this]
              simp
            rw [hzeroK, if_neg htT]

private lemma f11PDF_measurable : Measurable f11PDF := by
  unfold f11PDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma f11Density_measurable :
    Measurable (fun x : ℝ => ENNReal.ofReal (f11PDF x)) :=
  ENNReal.measurable_ofReal.comp f11PDF_measurable

private lemma f11PDF_of_nonpos (x : ℝ) (hx : x ≤ 0) : f11PDF x = 0 := by
  unfold f11PDF
  rw [if_neg (not_lt.mpr hx)]

private lemma f11PDF_of_pos (x : ℝ) (hx : 0 < x) :
    f11PDF x = 1 / (Real.pi * Real.sqrt x * (1 + x)) := by
  unfold f11PDF
  rw [if_pos hx]

private lemma ratio_map_gamma_half :
    Measure.map (fun p : ℝ × ℝ => p.1 / p.2)
      ((ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
        (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)))
      = f11Measure := by
  apply Measure.ext
  intro T hT
  classical
  rw [ratio_map_apply_eq T hT]
  unfold f11Measure
  rw [withDensity_apply _ hT]
  have hzero : ∀ᵐ x ∂volume, x ∈ Set.Iic (0 : ℝ) → ENNReal.ofReal (f11PDF x) = 0 := by
    filter_upwards with x hx
    rw [f11PDF_of_nonpos x hx]
    simp
  have htmp := setLIntegral_eq_Ioi_indicator T hT
    (fun x : ℝ => ENNReal.ofReal (f11PDF x)) f11Density_measurable hzero
  rw [htmp]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have hxpos : 0 < x := hx
  by_cases hxT : x ∈ T
  · simp only [if_pos hxT]
    congr 1
    exact (f11PDF_of_pos x hxpos).symm
  · simp only [if_neg hxT]

private lemma normalPair_map_square_pair :
    Measure.map (fun p : ℝ × ℝ => (p.1 ^ 2, p.2 ^ 2)) normalPair =
      (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
        (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)) := by
  haveI hprob : IsProbabilityMeasure stdNormal := by
    unfold stdNormal
    infer_instance
  haveI hsf : SFinite stdNormal := inferInstance
  calc Measure.map (fun p : ℝ × ℝ => (p.1 ^ 2, p.2 ^ 2)) normalPair
      = (Measure.map (fun x : ℝ => x ^ 2) stdNormal).prod
          (Measure.map (fun x : ℝ => x ^ 2) stdNormal) := by
          have h := (Measure.map_prod_map stdNormal stdNormal
            (by fun_prop : Measurable fun x : ℝ => x ^ 2)
            (by fun_prop : Measurable fun x : ℝ => x ^ 2)).symm
          have hfun : Prod.map (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) =
              (fun p : ℝ × ℝ => (p.1 ^ 2, p.2 ^ 2)) := by
            funext p
            rfl
          simpa [normalPair, hfun] using h
    _ = (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
          (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)) := by
          rw [square_map_stdNormal]

private lemma Z4_map_eq_f11 : Measure.map Z4 normalPair = f11Measure := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 ^ 2, p.2 ^ 2)
  let R : ℝ × ℝ → ℝ := fun q => q.1 / q.2
  have hFmeas : Measurable F := by
    unfold F
    fun_prop
  have hRmeas : Measurable R := by
    unfold R
    exact measurable_fst.div measurable_snd
  have hcomp : Z4 = R ∘ F := by
    funext p
    unfold Z4 R F
    rfl
  calc Measure.map Z4 normalPair
      = Measure.map (R ∘ F) normalPair := by rw [hcomp]
    _ = Measure.map R (Measure.map F normalPair) :=
        (Measure.map_map hRmeas hFmeas).symm
    _ = Measure.map R
          ((ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
            (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ))) := by
        rw [show Measure.map F normalPair =
            (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
              (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)) from
          normalPair_map_square_pair]
    _ = f11Measure := by
        change Measure.map (fun q : ℝ × ℝ => q.1 / q.2)
          ((ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).prod
            (ProbabilityTheory.gammaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ))) = f11Measure
        exact ratio_map_gamma_half

theorem p1_5 : p1_5_stmt := by
  refine ⟨Z1_map_eq_chiSq, Z2_map_eq_gaussian, Z3_map_ne_t2, ?_⟩
  exact Z4_map_eq_f11

end

end awesome_exams.ma212.final.y2019_spring.p1_5
