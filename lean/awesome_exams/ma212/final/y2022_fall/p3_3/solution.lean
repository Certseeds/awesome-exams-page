module

public import awesome_exams.ma212.final.y2022_fall.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_3

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

private lemma integrableOn_Ioo_of_continuous {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioo a b) volume := by
  have hclosed : IntegrableOn f (Set.Icc a b) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
  exact hclosed.mono_set Set.Ioo_subset_Icc_self

private lemma setIntegral_Ioo_eq_interval (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma volume_between {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ Set.Ioo a b, f x ≤ g x)
    (hint : IntegrableOn (fun x => g x - f x) (Set.Ioo a b) volume) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ x in Set.Ioo a b, (g x - f x) ∂volume) := by
  let S := {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (f p.1) (g p.1)}
  have hSmeas : MeasurableSet S := by
    have hfst : Measurable (fun p : ℝ × ℝ => p.1) := by fun_prop
    have hsnd : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
    have hf' : Measurable (fun p : ℝ × ℝ => f p.1) := hf.measurable.comp hfst
    have hg' : Measurable (fun p : ℝ × ℝ => g p.1) := hg.measurable.comp hfst
    have hm1 : MeasurableSet {p : ℝ × ℝ | a < p.1} :=
      measurableSet_lt measurable_const hfst
    have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < b} :=
      measurableSet_lt hfst measurable_const
    have hm3 : MeasurableSet {p : ℝ × ℝ | f p.1 < p.2} :=
      measurableSet_lt hf' hsnd
    have hm4 : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
      measurableSet_lt hsnd hg'
    have hset : S = ({p : ℝ × ℝ | a < p.1} ∩ {p : ℝ × ℝ | p.1 < b}) ∩
        ({p : ℝ × ℝ | f p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < g p.1}) := by
      ext p
      simp [S, Set.mem_Ioo, and_assoc]
    rw [hset]
    exact (hm1.inter hm2).inter (hm3.inter hm4)
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hSmeas]
  have hinner : ∀ x : ℝ, (volume : Measure ℝ) {y : ℝ | (x, y) ∈ S} =
      if x ∈ Set.Ioo a b then ENNReal.ofReal (g x - f x) else 0 := by
    intro x
    by_cases hx : x ∈ Set.Ioo a b
    · rw [if_pos hx]
      have hsec : {y : ℝ | (x, y) ∈ S} = Set.Ioo (f x) (g x) := by
        ext y
        change (x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo (f x) (g x)) ↔
          y ∈ Set.Ioo (f x) (g x)
        simp [hx]
      rw [hsec, Real.volume_Ioo]
    · rw [if_neg hx]
      have hsec : {y : ℝ | (x, y) ∈ S} = ∅ := by
        ext y
        change (x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo (f x) (g x)) ↔
          y ∈ (∅ : Set ℝ)
        simp [hx]
      rw [hsec]
      simp
  have hinner' : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' S) =
      if x ∈ Set.Ioo a b then ENNReal.ofReal (g x - f x) else 0 := by
    intro x
    exact hinner x
  simp_rw [hinner']
  rw [show (∫⁻ x : ℝ,
        (if x ∈ Set.Ioo a b then ENNReal.ofReal (g x - f x) else 0) ∂volume) =
      ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (g x - f x) ∂volume by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Set.Ioo a b
    · simp [Set.indicator_of_mem hx, hx]
    · simp [Set.indicator_of_notMem hx, hx]]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
  exact sub_nonneg.mpr (hfg x hx)

private lemma sqrt_sub_sq_integral :
    ∫ x in Set.Ioo (0 : ℝ) 1, (Real.sqrt x - x ^ 2) = 1 / 3 := by
  rw [setIntegral_Ioo_eq_interval _ zero_le_one]
  have h1 : IntervalIntegrable (fun x : ℝ => Real.sqrt x) volume 0 1 :=
    Real.continuous_sqrt.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    ((continuous_id.pow 2 : Continuous fun x : ℝ => x ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2,
    show (∫ x in (0 : ℝ)..1, Real.sqrt x) =
      ∫ x in (0 : ℝ)..1, x ^ (1 / 2 : ℝ) by
        congr with x
        exact Real.sqrt_eq_rpow x,
    integral_rpow (a := (0 : ℝ)) (b := 1) (r := (1 / 2 : ℝ)) (Or.inl (by norm_num)),
    integral_pow 2]
  norm_num

private lemma integral_sqrt_sub_sq_quarter :
    ∫ x in Set.Ioo (0 : ℝ) (1 / 4), (Real.sqrt x - x ^ 2) = 5 / 64 := by
  rw [setIntegral_Ioo_eq_interval _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h1 : IntervalIntegrable (fun x : ℝ => Real.sqrt x) volume 0 (1 / 4) :=
    Real.continuous_sqrt.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 (1 / 4) :=
    ((continuous_id.pow 2 : Continuous fun x : ℝ => x ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2,
    show (∫ x in (0 : ℝ)..(1 / 4), Real.sqrt x) =
      ∫ x in (0 : ℝ)..(1 / 4), x ^ (1 / 2 : ℝ) by
        congr with x
        exact Real.sqrt_eq_rpow x,
    integral_rpow (a := (0 : ℝ)) (b := (1 / 4)) (r := (1 / 2 : ℝ))
      (Or.inl (by norm_num)),
    integral_pow 2]
  norm_num

private lemma hfg_sqrt_sq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    x ^ 2 ≤ Real.sqrt x := by
  intro x hx
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx.2.le
  have hxeq : x ^ 2 = (Real.sqrt x) ^ 4 := by
    conv_lhs =>
      rw [show x = Real.sqrt x * Real.sqrt x from
        (Real.mul_self_sqrt hx0).symm]
    ring
  rw [hxeq]
  have hle : (Real.sqrt x) ^ 4 ≤ (Real.sqrt x) ^ 1 := by
    apply pow_le_pow_of_le_one hs0 hs1
    norm_num
  simpa using hle

private lemma volume_sub_region33 :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      p.2 ∈ Set.Ioo (p.1 ^ 2) (Real.sqrt p.1)} = ENNReal.ofReal (5 / 64) := by
  have h := volume_between (a := (0 : ℝ)) (b := (1 / 4))
    (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => Real.sqrt x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by fun_prop) Real.continuous_sqrt
    (by
      intro x hx
      exact hfg_sqrt_sq x ⟨hx.1, by linarith [hx.2]⟩)
    (by
      refine IntegrableOn.congr_fun
        (integrableOn_Ioo_of_continuous (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (f := fun x : ℝ => Real.sqrt x - x ^ 2) (by fun_prop)) ?_ measurableSet_Ioo
      intro x _
      rfl)
  rw [h, integral_sqrt_sub_sq_quarter]

private lemma volume_region33 : volume region33 = ENNReal.ofReal (1 / 3) := by
  have h := volume_between (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => Real.sqrt x)
    zero_le_one (by fun_prop) Real.continuous_sqrt hfg_sqrt_sq
    (by
      refine IntegrableOn.congr_fun
        (integrableOn_Ioo_of_continuous zero_le_one (f := fun x : ℝ => Real.sqrt x - x ^ 2)
          (by fun_prop)) ?_ measurableSet_Ioo
      intro x _
      rfl)
  calc volume region33 =
      volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        p.2 ∈ Set.Ioo (p.1 ^ 2) (Real.sqrt p.1)} := by
        congr 1
        ext p
        simp only [region33, Set.mem_ofPred_eq, Set.mem_Ioo]
        tauto
    _ = ENNReal.ofReal
        (∫ x in Set.Ioo (0 : ℝ) 1, (Real.sqrt x - x ^ 2) ∂volume) := h
    _ = ENNReal.ofReal (1 / 3) := by rw [sqrt_sub_sq_integral]

private lemma measurableSet_between (a b : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧
      p.2 ∈ Set.Ioo (f p.1) (g p.1)} := by
  have hfst : Measurable (fun p : ℝ × ℝ => p.1) := by fun_prop
  have hsnd : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
  have hf' : Measurable (fun p : ℝ × ℝ => f p.1) := hf.measurable.comp hfst
  have hg' : Measurable (fun p : ℝ × ℝ => g p.1) := hg.measurable.comp hfst
  have hm1 : MeasurableSet {p : ℝ × ℝ | a < p.1} :=
    measurableSet_lt measurable_const hfst
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < b} :=
    measurableSet_lt hfst measurable_const
  have hm3 : MeasurableSet {p : ℝ × ℝ | f p.1 < p.2} :=
    measurableSet_lt hf' hsnd
  have hm4 : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
    measurableSet_lt hsnd hg'
  have hset : {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧
      p.2 ∈ Set.Ioo (f p.1) (g p.1)} =
      ({p : ℝ × ℝ | a < p.1} ∩ {p : ℝ × ℝ | p.1 < b}) ∩
        ({p : ℝ × ℝ | f p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < g p.1}) := by
    ext p
    simp [Set.mem_Ioo, and_assoc]
  rw [hset]
  exact (hm1.inter hm2).inter (hm3.inter hm4)

private lemma measurableSet_region33 : MeasurableSet region33 := by
  have hfst : Measurable (fun p : ℝ × ℝ => p.1) := by fun_prop
  have hsnd : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
  have hsq : Measurable (fun p : ℝ × ℝ => p.1 ^ 2) := by fun_prop
  have hsqrt : Measurable (fun p : ℝ × ℝ => Real.sqrt p.1) :=
    Real.continuous_sqrt.measurable.comp hfst
  have hm1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    measurableSet_lt measurable_const hfst
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < 1} :=
    measurableSet_lt hfst measurable_const
  have hm3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 < p.2} :=
    measurableSet_lt hsq hsnd
  have hm4 : MeasurableSet {p : ℝ × ℝ | p.2 < Real.sqrt p.1} :=
    measurableSet_lt hsnd hsqrt
  have hset : region33 =
      ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p : ℝ × ℝ | p.1 < 1}) ∩
        ({p : ℝ × ℝ | p.1 ^ 2 < p.2} ∩ {p : ℝ × ℝ | p.2 < Real.sqrt p.1}) := by
    ext p
    simp [region33, and_assoc]
  rw [hset]
  exact (hm1.inter hm2).inter (hm3.inter hm4)

theorem p3_3_1 : p3_3_1_stmt := by
  unfold p3_3_1_stmt
  rw [show uniformRegion33 =
      ProbabilityTheory.cond volume region33 from rfl]
  rw [ProbabilityTheory.cond, volume_region33]
  have hinv : (ENNReal.ofReal (1 / 3))⁻¹ = ENNReal.ofReal (3 : ℝ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    congr 1
    norm_num
  rw [hinv]
  have hfun : (fun p : ℝ × ℝ => ENNReal.ofReal
      (if 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1
        then (3 : ℝ) else 0)) =
      region33.indicator (fun _ : ℝ × ℝ => ENNReal.ofReal (3 : ℝ)) := by
    funext p
    by_cases hp : p ∈ region33
    · have hp' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1 := hp
      simp [Set.indicator_of_mem hp, hp']
    · have hp' : ¬ (0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1) := hp
      simp [Set.indicator_of_notMem hp, hp']
  rw [hfun, MeasureTheory.withDensity_indicator measurableSet_region33]
  rw [show (fun _ : ℝ × ℝ => ENNReal.ofReal (3 : ℝ)) =
      ENNReal.ofReal (3 : ℝ) • (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) by
    funext p
    simp]
  rw [MeasureTheory.withDensity_smul (ENNReal.ofReal (3 : ℝ))
    (f := fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) measurable_const]
  rw [show (volume.restrict region33).withDensity
        (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) = volume.restrict region33 from by
    simpa using MeasureTheory.withDensity_one (μ := volume.restrict region33)]

private lemma uniformRegion33_eq_smul_restrict :
    uniformRegion33 = ENNReal.ofReal (3 : ℝ) • volume.restrict region33 := by
  unfold uniformRegion33 ProbabilityTheory.cond
  rw [volume_region33]
  have hinv : (ENNReal.ofReal (1 / 3))⁻¹ = ENNReal.ofReal (3 : ℝ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    congr 1
    norm_num
  rw [hinv]

private lemma uniform_real_apply {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    uniformRegion33.real S = 3 * volume.real (S ∩ region33) := by
  rw [uniformRegion33_eq_smul_restrict, Measure.real_def, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply hS, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), ← Measure.real_def]

private lemma uniform_instProbability : IsProbabilityMeasure uniformRegion33 := by
  unfold uniformRegion33
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [volume_region33]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  · rw [volume_region33]
    exact ENNReal.ofReal_ne_top

theorem p3_3_2 : p3_3_2_stmt := by
  unfold p3_3_2_stmt
  intro hInd
  haveI : IsProbabilityMeasure uniformRegion33 := uniform_instProbability
  let f : (ℝ × ℝ) → ℝ := fun p => p.1
  let g : (ℝ × ℝ) → ℝ := fun p => p.2
  change ProbabilityTheory.IndepFun f g uniformRegion33 at hInd
  let s : Set ℝ := Set.Iio (1 / 4)
  let t : Set ℝ := Set.Iio (1 / 2)
  have hsm : MeasurableSet s := measurableSet_Iio
  have htm : MeasurableSet t := measurableSet_Iio
  have hfmeas : Measurable f := by fun_prop
  have hgmeas : Measurable g := by fun_prop
  have hAmeas : MeasurableSet (f ⁻¹' s) := hfmeas hsm
  have hBmeas : MeasurableSet (g ⁻¹' t) := hgmeas htm
  have hAr : f ⁻¹' s ∩ region33 =
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
        p.2 ∈ Set.Ioo (p.1 ^ 2) (Real.sqrt p.1)} := by
    ext p
    simp only [f, s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
      region33, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hp1, h0, h1, h2, h3⟩
      exact ⟨⟨h0, hp1⟩, h2, h3⟩
    · rintro ⟨⟨h0, hp1⟩, h2, h3⟩
      exact ⟨hp1, h0, by linarith, h2, h3⟩
  have hvolA : volume (f ⁻¹' s ∩ region33) = ENNReal.ofReal (5 / 64) := by
    rw [hAr, volume_sub_region33]
  have hAreal : uniformRegion33.real (f ⁻¹' s) = 15 / 64 := by
    rw [uniform_real_apply hAmeas, Measure.real_def, hvolA,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 64)]
    norm_num
  have hAB : f ⁻¹' s ∩ g ⁻¹' t ∩ region33 = f ⁻¹' s ∩ region33 := by
    ext p
    simp only [f, g, s, t, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
      region33, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hpA, _⟩, h0, h1, h2, h3⟩
      exact ⟨hpA, h0, h1, h2, h3⟩
    · rintro ⟨hpA, h0, h1, h2, h3⟩
      refine ⟨⟨hpA, ?_⟩, h0, h1, h2, h3⟩
      have hsqrt_lt : Real.sqrt p.1 < 1 / 2 := by
        have h1' : Real.sqrt p.1 < Real.sqrt (1 / 4) :=
          Real.sqrt_lt_sqrt (le_of_lt h0) hpA
        have hsqrt14 : Real.sqrt (1 / 4) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rwa [hsqrt14] at h1'
      exact lt_trans h3 hsqrt_lt
  have hABreal : uniformRegion33.real (f ⁻¹' s ∩ g ⁻¹' t) =
      uniformRegion33.real (f ⁻¹' s) := by
    rw [uniform_real_apply (hAmeas.inter hBmeas), uniform_real_apply hAmeas, hAB]
  let R : Set (ℝ × ℝ) :=
    Set.Ioo (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Ioo (1 / 2 : ℝ) (2 / 3)
  have hRsub : R ⊆ (g ⁻¹' t)ᶜ ∩ region33 := by
    intro p hp
    simp only [R, Set.mem_prod, Set.mem_Ioo] at hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    constructor
    · simp only [Set.mem_compl_iff, Set.mem_preimage, g, t, Set.mem_Iio]
      linarith
    · simp only [region33, Set.mem_ofPred_eq]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · have hsqrt : (2 / 3 : ℝ) ≤ Real.sqrt p.1 :=
          Real.le_sqrt_of_sq_le (by nlinarith)
        linarith
  have hRvol_pos : 0 < volume.real R := by
    change 0 < volume.real (Set.Ioo (1 / 2 : ℝ) (2 / 3) ×ˢ
      Set.Ioo (1 / 2 : ℝ) (2 / 3))
    rw [Measure.real_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
      Real.volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 2)]
    norm_num
  have hBcmeas : MeasurableSet (g ⁻¹' t)ᶜ := hBmeas.compl
  have hfin : volume ((g ⁻¹' t)ᶜ ∩ region33) ≠ ∞ := by
    have hle : volume ((g ⁻¹' t)ᶜ ∩ region33) ≤ volume region33 :=
      measure_mono Set.inter_subset_right
    rw [volume_region33] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hBc_pos : 0 < uniformRegion33.real (g ⁻¹' t)ᶜ := by
    rw [uniform_real_apply hBcmeas]
    have hmono : volume.real R ≤ volume.real ((g ⁻¹' t)ᶜ ∩ region33) :=
      MeasureTheory.measureReal_mono hRsub (μ := volume) (h₂ := hfin)
    have hmul : 3 * volume.real R ≤
        3 * volume.real ((g ⁻¹' t)ᶜ ∩ region33) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hcompl := MeasureTheory.measureReal_compl (μ := uniformRegion33) hBmeas
  have huniv : uniformRegion33.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ]
    simp
  have hBlt : uniformRegion33.real (g ⁻¹' t) < 1 := by
    linarith
  have hreal : uniformRegion33.real (f ⁻¹' s ∩ g ⁻¹' t) =
      uniformRegion33.real (f ⁻¹' s) * uniformRegion33.real (g ⁻¹' t) := by
    have hM := hInd.measure_inter_preimage_eq_mul s t hsm htm
    have hM2 := congrArg ENNReal.toReal hM
    rw [ENNReal.toReal_mul] at hM2
    simpa only [Measure.real_def] using hM2
  have hEq : uniformRegion33.real (f ⁻¹' s) =
      uniformRegion33.real (f ⁻¹' s) * uniformRegion33.real (g ⁻¹' t) := by
    calc uniformRegion33.real (f ⁻¹' s)
        = uniformRegion33.real (f ⁻¹' s ∩ g ⁻¹' t) := hABreal.symm
      _ = uniformRegion33.real (f ⁻¹' s) *
            uniformRegion33.real (g ⁻¹' t) := hreal
  rw [hAreal] at hEq
  have hltmul : (15 / 64 : ℝ) * uniformRegion33.real (g ⁻¹' t) < 15 / 64 := by
    calc (15 / 64 : ℝ) * uniformRegion33.real (g ⁻¹' t)
        < (15 / 64 : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hBlt (by norm_num : (0 : ℝ) < 15 / 64)
      _ = 15 / 64 := by ring
  linarith

private lemma volume_vertical_line (a : ℝ) :
    volume {p : ℝ × ℝ | p.1 = a} = 0 := by
  have hset : {p : ℝ × ℝ | p.1 = a} =
      ({a} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp
  rw [hset, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton,
    zero_mul]

private lemma volume_diagonal :
    volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := by
    have hclosed : IsClosed {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd
    exact hclosed.measurableSet
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [hset, Real.volume_singleton]
  simp_rw [hslice]
  simp

private lemma integral_x_sub_sq (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Set.Ioo (0 : ℝ) t, (x - x ^ 2) = t ^ 2 / 2 - t ^ 3 / 3 := by
  rw [setIntegral_Ioo_eq_interval _ ht]
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 t :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 t :=
    ((continuous_id.pow 2 : Continuous fun x : ℝ => x ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, integral_id, integral_pow 2]
  ring

private lemma integral_sqrt_sub_id (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Set.Ioo (0 : ℝ) t, (Real.sqrt x - x) =
      (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) - t ^ 2 / 2 := by
  rw [setIntegral_Ioo_eq_interval _ ht]
  have h1 : IntervalIntegrable (fun x : ℝ => Real.sqrt x) volume 0 t :=
    Real.continuous_sqrt.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 t :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2,
    show (∫ x in (0 : ℝ)..t, Real.sqrt x) =
      ∫ x in (0 : ℝ)..t, x ^ (1 / 2 : ℝ) by
        congr with x
        exact Real.sqrt_eq_rpow x,
    integral_rpow (a := (0 : ℝ)) (b := t) (r := (1 / 2 : ℝ))
      (Or.inl (by norm_num)),
    integral_id]
  have hzero : (0 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 0 :=
    Real.zero_rpow (by norm_num)
  have hexp : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [hzero, hexp]
  ring

private lemma volume_between_sq_id {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 1) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) b ∧
      p.2 ∈ Set.Ioo (p.1 ^ 2) p.1} =
      ENNReal.ofReal (b ^ 2 / 2 - b ^ 3 / 3) := by
  have h := volume_between (a := (0 : ℝ)) (b := b)
    (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => x)
    h0 (by fun_prop) continuous_id
    (by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      nlinarith)
    (by
      refine IntegrableOn.congr_fun
        (integrableOn_Ioo_of_continuous h0 (f := fun x : ℝ => x - x ^ 2)
          (by fun_prop)) ?_ measurableSet_Ioo
      intro x _
      rfl)
  rw [h, integral_x_sub_sq b h0]

private lemma volume_between_id_sqrt {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 1) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) b ∧
      p.2 ∈ Set.Ioo p.1 (Real.sqrt p.1)} =
      ENNReal.ofReal ((2 / 3 : ℝ) * b ^ (3 / 2 : ℝ) - b ^ 2 / 2) := by
  have h := volume_between (a := (0 : ℝ)) (b := b)
    (f := fun x : ℝ => x) (g := fun x : ℝ => Real.sqrt x)
    h0 continuous_id Real.continuous_sqrt
    (by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      exact Real.le_sqrt_of_sq_le (by nlinarith))
    (by
      refine IntegrableOn.congr_fun
        (integrableOn_Ioo_of_continuous h0 (f := fun x : ℝ => Real.sqrt x - x)
          (by fun_prop)) ?_ measurableSet_Ioo
      intro x _
      rfl)
  rw [h, integral_sqrt_sub_id b h0]

private lemma sqrt_sub_id_integral_nonneg {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    0 ≤ ∫ x in Set.Ioo (0 : ℝ) t, (Real.sqrt x - x) := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioo
  intro x hx
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hx1 : x < 1 := by linarith [hx.2]
  have hle : x ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

private lemma measurable_U33 : Measurable U33 := by
  unfold U33
  exact Measurable.ite
    (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ => p.1)
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.2))
    measurable_const measurable_const

private lemma measurable_Z33 : Measurable Z33 := by
  unfold Z33
  exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.1).add measurable_U33

private lemma measurableSet_Z33_le (z : ℝ) :
    MeasurableSet {p : ℝ × ℝ | Z33 p ≤ z} := by
  change MeasurableSet (Z33 ⁻¹' Set.Iic z)
  exact measurable_Z33 measurableSet_Iic

theorem p3_3_3 : p3_3_3_stmt := by
  unfold p3_3_3_stmt
  intro z
  haveI : IsProbabilityMeasure uniformRegion33 := uniform_instProbability
  have hEmeas : MeasurableSet {p : ℝ × ℝ | Z33 p ≤ z} := measurableSet_Z33_le z
  by_cases hz0 : z ≤ 0
  · rw [if_pos hz0]
    rw [uniform_real_apply hEmeas]
    have hempty : {p : ℝ × ℝ | Z33 p ≤ z} ∩ region33 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      rcases hp with ⟨hpE, hpR⟩
      have hpR' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1 := by
        simpa only [region33, Set.mem_ofPred_eq] using hpR
      have hZpos : 0 < Z33 p := by
        unfold Z33 U33
        split_ifs with hle
        · linarith [hpR'.1]
        · linarith [hpR'.1]
      change Z33 p ≤ z at hpE
      linarith
    rw [hempty]
    simp [Measure.real_def]
  · rw [if_neg hz0]
    by_cases hz1 : z ≤ 1
    · rw [if_pos hz1]
      let O : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) z ∧
        p.2 ∈ Set.Ioo (p.1 ^ 2) p.1}
      have hOsub : O ⊆ {p : ℝ × ℝ | Z33 p ≤ z} ∩ region33 := by
        intro p hp
        dsimp only [O] at hp
        simp only [Set.mem_setOf_eq, Set.mem_Ioo] at hp
        rcases hp with ⟨⟨hx0, hxz⟩, ⟨hx2y, hyx⟩⟩
        have hx1 : p.1 < 1 := by linarith
        have hnot : ¬ p.1 ≤ p.2 := by linarith
        have hU : U33 p = 0 := by
          unfold U33
          simp [hnot]
        have hZ : Z33 p = p.1 := by
          unfold Z33
          rw [hU]
          ring
        have hxle_sqrt : p.1 ≤ Real.sqrt p.1 :=
          Real.le_sqrt_of_sq_le (by
            nlinarith [mul_nonneg (le_of_lt hx0) (sub_nonneg.mpr hx1.le)])
        refine ⟨?_, ?_⟩
        · change Z33 p ≤ z
          rw [hZ]
          linarith
        · simp only [region33, Set.mem_ofPred_eq]
          exact ⟨hx0, hx1, hx2y, lt_of_lt_of_le hyx hxle_sqrt⟩
      have hnull : volume (({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) \ O) = 0 := by
        apply measure_mono_null ?_ (volume_vertical_line z)
        intro p hp
        rcases hp with ⟨hpER, hpNotO⟩
        rcases hpER with ⟨hpE, hpR⟩
        change Z33 p ≤ z at hpE
        have hpR' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1 := by
          simpa only [region33, Set.mem_ofPred_eq] using hpR
        dsimp only [O] at hpNotO
        simp only [Set.mem_setOf_eq, Set.mem_Ioo] at hpNotO ⊢
        have hnot : ¬ p.1 ≤ p.2 := by
          intro hle
          have hU : U33 p = 1 := by
            unfold U33
            simp [hle]
          have hZ : Z33 p = p.1 + 1 := by
            unfold Z33
            rw [hU]
          rw [hZ] at hpE
          linarith [hpR'.1]
        have hyx : p.2 < p.1 := lt_of_not_ge hnot
        have hxle : p.1 ≤ z := by
          have hU : U33 p = 0 := by
            unfold U33
            simp [hnot]
          have hZ : Z33 p = p.1 := by
            unfold Z33
            rw [hU]
            ring
          rwa [hZ] at hpE
        by_cases hxz : p.1 < z
        · exfalso
          apply hpNotO
          exact ⟨⟨hpR'.1, hxz⟩, ⟨hpR'.2.2.1, hyx⟩⟩
        · exact le_antisymm hxle (le_of_not_gt hxz)
      have hvol_eq : volume ({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) = volume O :=
        (measure_eq_measure_of_null_sdiff hOsub hnull).symm
      have hzpos : 0 < z := lt_of_not_ge hz0
      have hOvol : volume O = ENNReal.ofReal (z ^ 2 / 2 - z ^ 3 / 3) := by
        dsimp only [O]
        exact volume_between_sq_id (le_of_lt hzpos) hz1
      have harea_nonneg : 0 ≤ z ^ 2 / 2 - z ^ 3 / 3 := by
        have hfac : z ^ 2 / 2 - z ^ 3 / 3 = z ^ 2 * (1 / 2 - z / 3) := by ring
        rw [hfac]
        apply mul_nonneg (sq_nonneg z)
        linarith
      have hreal_vol_eq : volume.real ({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) =
          volume.real O := by
        simpa only [Measure.real_def] using congrArg ENNReal.toReal hvol_eq
      rw [uniform_real_apply hEmeas, hreal_vol_eq, Measure.real_def, hOvol,
        ENNReal.toReal_ofReal harea_nonneg]
      ring
    · rw [if_neg hz1]
      by_cases hz2 : z ≤ 2
      · rw [if_pos hz2]
        let t : ℝ := z - 1
        have hz1_lt : 1 < z := lt_of_not_ge hz1
        have ht0 : 0 < t := by dsimp only [t]; linarith
        have ht1 : t ≤ 1 := by dsimp only [t]; linarith
        let O0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          p.2 ∈ Set.Ioo (p.1 ^ 2) p.1}
        let O1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) t ∧
          p.2 ∈ Set.Ioo p.1 (Real.sqrt p.1)}
        have hOsub : O0 ∪ O1 ⊆ {p : ℝ × ℝ | Z33 p ≤ z} ∩ region33 := by
          intro p hp
          rcases hp with hp0 | hp1
          · dsimp only [O0] at hp0
            simp only [Set.mem_setOf_eq, Set.mem_Ioo] at hp0
            rcases hp0 with ⟨⟨hx0, hx1⟩, ⟨hx2y, hyx⟩⟩
            have hnot : ¬ p.1 ≤ p.2 := by linarith
            have hU : U33 p = 0 := by
              unfold U33
              simp [hnot]
            have hZ : Z33 p = p.1 := by
              unfold Z33
              rw [hU]
              ring
            have hxle_sqrt : p.1 ≤ Real.sqrt p.1 :=
              Real.le_sqrt_of_sq_le (by
                nlinarith [mul_nonneg (le_of_lt hx0) (sub_nonneg.mpr hx1.le)])
            refine ⟨?_, ?_⟩
            · change Z33 p ≤ z
              rw [hZ]
              linarith
            · simp only [region33, Set.mem_ofPred_eq]
              exact ⟨hx0, hx1, hx2y, lt_of_lt_of_le hyx hxle_sqrt⟩
          · dsimp only [O1] at hp1
            simp only [Set.mem_setOf_eq, Set.mem_Ioo] at hp1
            rcases hp1 with ⟨⟨hx0, hxt⟩, ⟨hxy, hy_sqrt⟩⟩
            have hx1 : p.1 < 1 := by dsimp only [t] at hxt; linarith
            have hxle : p.1 ^ 2 ≤ p.1 := by
              nlinarith [mul_nonneg (le_of_lt hx0) (sub_nonneg.mpr hx1.le)]
            have hx2y : p.1 ^ 2 < p.2 := lt_of_le_of_lt hxle hxy
            have hU : U33 p = 1 := by
              unfold U33
              simp [le_of_lt hxy]
            have hZ : Z33 p = p.1 + 1 := by
              unfold Z33
              rw [hU]
            refine ⟨?_, ?_⟩
            · change Z33 p ≤ z
              rw [hZ]
              dsimp only [t] at hxt
              linarith
            · simp only [region33, Set.mem_ofPred_eq]
              exact ⟨hx0, hx1, hx2y, hy_sqrt⟩
        have hnull_lines : volume ({p : ℝ × ℝ | p.1 = t} ∪
            {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
          measure_union_null (volume_vertical_line t) volume_diagonal
        have hnull : volume (({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) \ (O0 ∪ O1)) = 0 := by
          apply measure_mono_null ?_ hnull_lines
          intro p hp
          rcases hp with ⟨hpER, hpNotO⟩
          rcases hpER with ⟨hpE, hpR⟩
          change Z33 p ≤ z at hpE
          have hpR' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1 := by
            simpa only [region33, Set.mem_ofPred_eq] using hpR
          by_cases hle : p.1 ≤ p.2
          · have hU : U33 p = 1 := by
              unfold U33
              simp [hle]
            have hZ : Z33 p = p.1 + 1 := by
              unfold Z33
              rw [hU]
            rw [hZ] at hpE
            have hxt_le : p.1 ≤ t := by dsimp only [t]; linarith
            by_cases hlt : p.1 < t
            · by_cases hxy : p.1 < p.2
              · have hmemO1 : p ∈ O1 := by
                  dsimp only [O1]
                  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
                  exact ⟨⟨hpR'.1, hlt⟩, ⟨hxy, hpR'.2.2.2⟩⟩
                exact absurd (Or.inr hmemO1) hpNotO
              · have hxy_eq : p.1 = p.2 := le_antisymm hle (le_of_not_gt hxy)
                exact Or.inr hxy_eq
            · have hxt_eq : p.1 = t := le_antisymm hxt_le (le_of_not_gt hlt)
              exact Or.inl hxt_eq
          · have hyx : p.2 < p.1 := lt_of_not_ge hle
            have hmemO0 : p ∈ O0 := by
              dsimp only [O0]
              simp only [Set.mem_setOf_eq, Set.mem_Ioo]
              exact ⟨⟨hpR'.1, hpR'.2.1⟩, ⟨hpR'.2.2.1, hyx⟩⟩
            exact absurd (Or.inl hmemO0) hpNotO
        have hvol_eq : volume ({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) =
            volume (O0 ∪ O1) :=
          (measure_eq_measure_of_null_sdiff hOsub hnull).symm
        have hO0meas : MeasurableSet O0 := by
          dsimp only [O0]
          exact measurableSet_between (0 : ℝ) 1
            (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => x)
            (by fun_prop) continuous_id
        have hO1meas : MeasurableSet O1 := by
          dsimp only [O1]
          exact measurableSet_between (0 : ℝ) t
            (f := fun x : ℝ => x) (g := fun x : ℝ => Real.sqrt x)
            continuous_id Real.continuous_sqrt
        have hdisj : Disjoint O0 O1 := by
          rw [Set.disjoint_left]
          intro p hp0 hp1
          dsimp only [O0, O1] at hp0 hp1
          simp only [Set.mem_setOf_eq, Set.mem_Ioo] at hp0 hp1
          linarith [hp0.2.2, hp1.2.1]
        have hO0vol : volume O0 = ENNReal.ofReal (1 / 6 : ℝ) := by
          dsimp only [O0]
          rw [volume_between_sq_id (b := (1 : ℝ)) zero_le_one le_rfl]
          norm_num
        have hO1vol : volume O1 =
            ENNReal.ofReal ((2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) - t ^ 2 / 2) := by
          dsimp only [O1]
          exact volume_between_id_sqrt (le_of_lt ht0) ht1
        have hA_nonneg : 0 ≤ (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) - t ^ 2 / 2 := by
          have hint := sqrt_sub_id_integral_nonneg (le_of_lt ht0) ht1
          rwa [integral_sqrt_sub_id t (le_of_lt ht0)] at hint
        have hreal_vol_eq : volume.real ({p : ℝ × ℝ | Z33 p ≤ z} ∩ region33) =
            volume.real (O0 ∪ O1) := by
          simpa only [Measure.real_def] using congrArg ENNReal.toReal hvol_eq
        rw [uniform_real_apply hEmeas, hreal_vol_eq,
          MeasureTheory.measureReal_union (μ := volume) (s₁ := O0) (s₂ := O1)
            hdisj hO1meas
            (by rw [hO0vol]; exact ENNReal.ofReal_ne_top)
            (by rw [hO1vol]; exact ENNReal.ofReal_ne_top)]
        simp only [Measure.real_def]
        rw [hO0vol, hO1vol,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 6),
          ENNReal.toReal_ofReal hA_nonneg]
        dsimp only [t]
        rw [Real.rpow_eq_pow]
        ring
      · rw [if_neg hz2]
        have hER : {p : ℝ × ℝ | Z33 p ≤ z} ∩ region33 = region33 := by
          ext p
          constructor
          · intro hp
            exact hp.2
          · intro hp
            have hp' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1 := by
              simpa only [region33, Set.mem_ofPred_eq] using hp
            have hz2lt : 2 < z := lt_of_not_ge hz2
            have hZlt : Z33 p < z := by
              unfold Z33 U33
              split_ifs with hle
              · linarith [hp'.2.1]
              · linarith [hp'.2.1]
            exact ⟨by change Z33 p ≤ z; linarith, hp⟩
        rw [uniform_real_apply hEmeas, hER]
        have hreg_real : volume.real region33 = 1 / 3 := by
          rw [Measure.real_def, volume_region33, ENNReal.toReal_ofReal (by norm_num)]
        rw [hreg_real]
        norm_num


theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_3
