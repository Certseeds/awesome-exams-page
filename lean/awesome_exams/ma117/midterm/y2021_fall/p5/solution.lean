module

public import awesome_exams.ma117.midterm.y2021_fall.p5.statement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p5

open Filter Topology MeasureTheory Set
open scoped ENNReal

public section

private noncomputable def permEquiv : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodComm))

private lemma permEquiv_measurePreserving :
    MeasurePreserving permEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ))
      volume volume := volume_preserving_prodAssoc
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodComm) :
        ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ)) volume volume := by
    have h := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)) hswap
    convert h using 1
    funext p
    rcases p with ⟨a, b, c⟩
    rfl
  exact h2.comp h1

private lemma tan_measurable : Measurable Real.tan := by
  have h : Real.tan = fun x : ℝ => Real.sin x / Real.cos x :=
    funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.measurable_sin.div Real.measurable_cos

private lemma regionR_measurable : MeasurableSet regionR := by
  have hfun : Measurable fun p : ℝ × ℝ => Real.tan p.1 ^ 2 / p.1 :=
    ((tan_measurable.comp measurable_fst).pow_const 2).div measurable_fst
  have hset : regionR = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ Real.pi / 4} ∩
      ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p | p.2 ≤ Real.tan p.1 ^ 2 / p.1}) := by
    ext p
    simp only [regionR, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [hset]
  refine ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter ?_
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd hfun)

private lemma revolveY_measurable : MeasurableSet (revolveY regionR) := by
  unfold revolveY
  exact regionR_measurable.preimage (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) =>
    (Real.sqrt (q.1 ^ 2 + q.2.2 ^ 2), q.2.1))

private abbrev S : Set ((ℝ × ℝ) × ℝ) :=
  {p : (ℝ × ℝ) × ℝ | (Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2), p.2) ∈ regionR}

private lemma sectionS (p : ℝ × ℝ) :
    volume {y : ℝ | (p, y) ∈ S} =
      if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ Real.pi / 4 then
        ENNReal.ofReal (Real.tan (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 /
          Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0 := by
  set r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2) with hr_def
  have hr_nonneg : 0 ≤ r := by
    rw [hr_def]
    exact Real.sqrt_nonneg _
  by_cases hle : r ≤ Real.pi / 4
  · rw [ite_eq_left hle]
    have hset : {y : ℝ | (p, y) ∈ S} = Set.Icc (0 : ℝ) (Real.tan r ^ 2 / r) := by
      ext y
      simp only [S, regionR, Set.mem_ofPred_eq, Set.mem_Icc]
      rw [← hr_def]
      constructor
      · rintro ⟨_, _, hy0, hy1⟩
        exact ⟨hy0, hy1⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨hr_nonneg, hle, hy0, hy1⟩
    rw [hset, Real.volume_Icc]
    simp only [sub_zero]
  · rw [ite_eq_right hle]
    have hset : {y : ℝ | (p, y) ∈ S} = ∅ := by
      ext y
      simp only [S, regionR, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [← hr_def]
      rintro ⟨_, hle', _, _⟩
      exact hle hle'
    rw [hset, measure_empty]

private lemma lintegral_Ioc_ofReal {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Set.Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma tan_sq_continuousOn :
    ContinuousOn (fun r : ℝ => Real.tan r ^ 2) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
  have hcos : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4), Real.cos x ≠ 0 := by
    intro x hx
    have hopen : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact (Real.cos_pos_of_mem_Ioo hopen).ne'
  have htan : ContinuousOn Real.tan (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
    have h : Real.tan = fun x : ℝ => Real.sin x / Real.cos x :=
      funext Real.tan_eq_sin_div_cos
    rw [h]
    exact ContinuousOn.div Real.continuous_sin.continuousOn
      Real.continuous_cos.continuousOn hcos
  exact htan.pow 2

private lemma integral_tan_sq :
    ∫ r in (0 : ℝ)..(Real.pi / 4), Real.tan r ^ 2 = 1 - Real.pi / 4 := by
  have hcos_ne : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 4), Real.cos x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 4)] at hx
    have hopen : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact (Real.cos_pos_of_mem_Ioo hopen).ne'
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun r : ℝ => Real.tan r - r) (Real.tan x ^ 2) x := by
    intro x hx
    have hcosx := hcos_ne x hx
    have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hcosx
    have hid : HasDerivAt (fun r : ℝ => r) 1 x := hasDerivAt_id' x
    have hsub : HasDerivAt (fun r : ℝ => Real.tan r - r) (1 / Real.cos x ^ 2 - 1) x := by
      convert htan.sub hid using 1
    convert hsub using 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcosx]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hint : IntervalIntegrable (fun r : ℝ => Real.tan r ^ 2) volume (0 : ℝ) (Real.pi / 4) :=
    tan_sq_continuousOn.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.tan_pi_div_four, Real.tan_zero, sub_zero]

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have hpre : permEquiv ⁻¹' (revolveY regionR) = S := by
    ext p
    rfl
  have hmeasS : MeasurableSet S := by
    rw [← hpre]
    exact revolveY_measurable.preimage permEquiv.measurable
  have hvol : volume (revolveY regionR) = volume S := by
    have h := permEquiv_measurePreserving.measure_preimage revolveY_measurable.nullMeasurableSet
    rw [hpre] at h
    exact h.symm
  rw [hvol, Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.prod_apply hmeasS]
  change ∫⁻ p : ℝ × ℝ, volume {y : ℝ | (p, y) ∈ S} =
    ENNReal.ofReal (2 * Real.pi - Real.pi ^ 2 / 2)
  simp_rw [sectionS]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ Real.pi / 4 then
      ENNReal.ofReal (Real.tan (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 /
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    else 0
  change ∫⁻ p : ℝ × ℝ, F p = ENNReal.ofReal (2 * Real.pi - Real.pi ^ 2 / 2)
  rw [← lintegral_comp_polarCoord_symm F]
  have hpoint : Set.EqOn
      (fun q : ℝ × ℝ => ENNReal.ofReal q.1 • F (polarCoord.symm q))
      (fun q : ℝ × ℝ =>
        if q.1 ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan q.1 ^ 2) else 0)
      polarCoord.target := by
    intro q hq
    rw [polarCoord_target] at hq
    have hrpos : 0 < q.1 := hq.1
    have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq q.2]
    have hrad : Real.sqrt ((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) = q.1 := by
      rw [hsq, Real.sqrt_sq (le_of_lt hrpos)]
    dsimp only [F]
    rw [hrad]
    by_cases hle : q.1 ≤ Real.pi / 4
    · rw [ite_eq_left hle, ite_eq_left hle, smul_eq_mul, ← ENNReal.ofReal_mul (le_of_lt hrpos)]
      congr 1
      field_simp [hrpos.ne']
    · rw [ite_eq_right hle, ite_eq_right hle]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [polarCoord_target]
  let G : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if q.1 ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan q.1 ^ 2) else 0
  have hGmeas : Measurable G := by
    dsimp only [G]
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const)
    · exact ENNReal.measurable_ofReal.comp ((tan_measurable.comp measurable_fst).pow_const 2)
    · exact measurable_const
  change ∫⁻ q in (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi), G q = _
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setLIntegral_prod G hGmeas.aemeasurable]
  have hinner : ∀ r : ℝ, (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ)) =
      (if r ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan r ^ 2) else 0) *
        ENNReal.ofReal (2 * Real.pi) := by
    intro r
    dsimp only [G]
    rw [show (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        (if r ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan r ^ 2) else 0)) =
        (if r ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan r ^ 2) else 0) *
          volume (Set.Ioo (-Real.pi) Real.pi) from setLIntegral_const _ _]
    rw [Real.volume_Ioo]
    congr 1
    ring_nf
  simp_rw [hinner]
  let K : ℝ → ℝ≥0∞ :=
    (Set.Ioc (0 : ℝ) (Real.pi / 4)).indicator (fun r => ENNReal.ofReal (Real.tan r ^ 2))
  have hKeq : ∀ r ∈ Set.Ioi (0 : ℝ),
      (if r ≤ Real.pi / 4 then ENNReal.ofReal (Real.tan r ^ 2) else 0) *
          ENNReal.ofReal (2 * Real.pi) =
        K r * ENNReal.ofReal (2 * Real.pi) := by
    intro r hr
    have hrpos : 0 < r := hr
    by_cases hle : r ≤ Real.pi / 4
    · have hmem : r ∈ Set.Ioc (0 : ℝ) (Real.pi / 4) := ⟨hrpos, hle⟩
      rw [ite_eq_left hle]
      simp only [K, Set.indicator_of_mem hmem]
    · have hnot : r ∉ Set.Ioc (0 : ℝ) (Real.pi / 4) := fun h => hle h.2
      rw [ite_eq_right hle]
      simp only [K, Set.indicator_of_notMem hnot]
  rw [setLIntegral_congr_fun measurableSet_Ioi hKeq]
  have hKmeas : Measurable K := by
    dsimp only [K]
    exact (ENNReal.measurable_ofReal.comp
      ((tan_measurable.pow_const 2))).indicator measurableSet_Ioc
  have hIoi : (∫⁻ r in Set.Ioi (0 : ℝ), K r * ENNReal.ofReal (2 * Real.pi)) =
      ∫⁻ r : ℝ, K r * ENNReal.ofReal (2 * Real.pi) := by
    rw [← lintegral_indicator measurableSet_Ioi
      (fun r => K r * ENNReal.ofReal (2 * Real.pi))]
    apply lintegral_congr
    intro r
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr]
      have hz : K r = 0 := by
        apply Set.indicator_of_notMem
        intro hmem
        exact hr hmem.1
      simp [hz]
  rw [hIoi, lintegral_mul_const _ hKmeas]
  dsimp only [K]
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : ContinuousOn (fun r : ℝ => Real.tan r ^ 2) (Set.Icc (0 : ℝ) (Real.pi / 4)) :=
    tan_sq_continuousOn
  have hnn : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 ≤ Real.tan r ^ 2 := by
    intro r _
    positivity
  rw [lintegral_Ioc_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 4) hcont hnn]
  rw [integral_tan_sq]
  have hpi4 : 0 ≤ 1 - Real.pi / 4 := by
    have := Real.pi_lt_four
    linarith
  rw [← ENNReal.ofReal_mul hpi4]
  congr 1
  ring

end

end awesome_exams.ma117.midterm.y2021_fall.p5
