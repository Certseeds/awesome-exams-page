module

public import awesome_exams.ma212.final.y2022_fall.p3_1.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

private def rect : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 5

private lemma measurableSet_rect : MeasurableSet rect :=
  measurableSet_Ioo.prod measurableSet_Ioo

private noncomputable def pdf31 (C : ℝ) (p : ℝ × ℝ) : ℝ := jointPDF31 C p.1 p.2

private lemma jointPDF31_eq_indicator (C : ℝ) :
    pdf31 C = rect.indicator (fun p : ℝ × ℝ => p.1 / 5 + C * p.2) := by
  funext p
  unfold pdf31 jointPDF31 rect
  by_cases h : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ p.2 < 5
  · have hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 5 := by
      simp only [Set.mem_prod, Set.mem_Ioo]
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
    simp [h, hp]
  · have hp : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 5 := by
      simp only [Set.mem_prod, Set.mem_Ioo]
      exact fun hp => h ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
    simp [h, hp]

private lemma jointPDF31_nonneg {C : ℝ} (hC : 0 ≤ C) (p : ℝ × ℝ) :
    0 ≤ pdf31 C p := by
  rw [jointPDF31_eq_indicator C]
  by_cases hp : p ∈ rect
  · simp only [Set.indicator_of_mem hp]
    have hmem : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ p.2 < 5 := by
      simpa [rect, Set.mem_prod, Set.mem_Ioo, and_assoc] using hp
    have h1 : 0 ≤ p.1 / 5 := by linarith [hmem.1]
    have h2 : 0 ≤ C * p.2 := mul_nonneg hC (by linarith [hmem.2.2.1])
    linarith
  · simp [Set.indicator_of_notMem hp]

private lemma measurable_jointPDF31 (C : ℝ) : Measurable (pdf31 C) := by
  rw [jointPDF31_eq_indicator C]
  exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 / 5 + C * p.2))).indicator
    measurableSet_rect

private lemma integrableOn_rect_linear (a b c d C : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 / 5 + C * p.2)
      (Set.Ioo a b ×ˢ Set.Ioo c d) volume := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 / 5 + C * p.2) := by fun_prop
  have hcompact : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed : IntegrableOn (fun p : ℝ × ℝ => p.1 / 5 + C * p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) volume :=
    ContinuousOn.integrableOn_compact hcompact hcont.continuousOn
  exact hclosed.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

private lemma setIntegral_Ioo_eq_interval (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integral_rect_linear (a b c d C : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, (p.1 / 5 + C * p.2) ∂volume =
      (b ^ 2 - a ^ 2) * (d - c) / 10 + C * (b - a) * (d ^ 2 - c ^ 2) / 2 := by
  have hint := integrableOn_rect_linear a b c d C
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.volume_eq_prod ℝ ℝ] at hint
  rw [MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => p.1 / 5 + C * p.2) hint]
  have hinner : ∀ x : ℝ,
      ∫ y in Set.Ioo c d, (x / 5 + C * y) =
        (x / 5) * (d - c) + C * ((d ^ 2 - c ^ 2) / 2) := by
    intro x
    rw [setIntegral_Ioo_eq_interval _ hcd]
    have hc1 : Continuous (fun y : ℝ => x / 5) := continuous_const
    have hc2 : Continuous (fun y : ℝ => C * y) := continuous_const.mul continuous_id
    rw [show (fun y : ℝ => x / 5 + C * y) =
        fun y => (x / 5) + C * y by rfl]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring
  simp_rw [hinner]
  have hcont : Continuous (fun x : ℝ => (x / 5) * (d - c) + C * ((d ^ 2 - c ^ 2) / 2)) := by
    fun_prop
  rw [setIntegral_Ioo_eq_interval _ hab]
  have hcA : Continuous (fun x : ℝ => (x / 5) * (d - c)) := by fun_prop
  have hcB : Continuous (fun x : ℝ => C * ((d ^ 2 - c ^ 2) / 2)) := continuous_const
  rw [show (fun x : ℝ => (x / 5) * (d - c) + C * ((d ^ 2 - c ^ 2) / 2)) =
      fun x => ((d - c) / 5) * x + C * ((d ^ 2 - c ^ 2) / 2) by
    funext x; ring]
  have hAint : IntervalIntegrable (fun x : ℝ => ((d - c) / 5) * x) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => ((d - c) / 5) * x).intervalIntegrable a b
  have hBint : IntervalIntegrable (fun _ : ℝ => C * ((d ^ 2 - c ^ 2) / 2))
      volume a b :=
    (continuous_const : Continuous fun _ : ℝ => C * ((d ^ 2 - c ^ 2) / 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (f := fun x : ℝ => ((d - c) / 5) * x)
      (g := fun _ : ℝ => C * ((d ^ 2 - c ^ 2) / 2)) hAint hBint,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private lemma integrable_jointPDF31 (C : ℝ) : Integrable (pdf31 C) volume := by
  rw [jointPDF31_eq_indicator C, MeasureTheory.integrable_indicator_iff measurableSet_rect]
  exact integrableOn_rect_linear 0 1 1 5 C

private lemma jointMeasure31_univ_eq {C : ℝ} (hC : 0 ≤ C) :
    jointMeasure31 C Set.univ =
      ENNReal.ofReal (∫ p in rect, (p.1 / 5 + C * p.2) ∂volume) := by
  rw [jointMeasure31, MeasureTheory.withDensity_apply' _ Set.univ, MeasureTheory.Measure.restrict_univ]
  change ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (pdf31 C p) ∂volume =
      ENNReal.ofReal (∫ p in rect, (p.1 / 5 + C * p.2) ∂volume)
  have hmeas := measurable_jointPDF31 C
  have hnn : 0 ≤ᵐ[volume] pdf31 C := ae_of_all _ (jointPDF31_nonneg hC)
  have hint := integrable_jointPDF31 C
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [jointPDF31_eq_indicator C, MeasureTheory.integral_indicator measurableSet_rect]

private lemma real_jointMeasure31_eq_integral (C : ℝ) (hC : 0 ≤ C)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (jointMeasure31 C).real S = ∫ p in S, pdf31 C p ∂volume := by
  rw [jointMeasure31, MeasureTheory.withDensity_real_apply' _ S]
  have hnn : 0 ≤ᵐ[volume.restrict S] pdf31 C :=
    ae_of_all _ (jointPDF31_nonneg hC)
  have hmeas : AEStronglyMeasurable (pdf31 C) (volume.restrict S) :=
    (measurable_jointPDF31 C).aestronglyMeasurable
  exact (MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hmeas).symm

private lemma real_jointMeasure31_preimage_rect (C : ℝ) (hC : 0 ≤ C)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (jointMeasure31 C).real S =
      ∫ p in S ∩ rect, (p.1 / 5 + C * p.2) ∂volume := by
  rw [real_jointMeasure31_eq_integral C hC S hS, jointPDF31_eq_indicator C,
    MeasureTheory.setIntegral_indicator measurableSet_rect]

theorem p3_1_1 : p3_1_1_stmt := by
  constructor
  · rw [jointMeasure31_univ_eq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    have hval : ∫ p in rect, (p.1 / 5 + (1 / 20 : ℝ) * p.2) ∂volume = 1 := by
      have h := integral_rect_linear 0 1 1 5 (1 / 20) (by norm_num) (by norm_num)
      norm_num at h
      simpa [rect] using h
    rw [hval]
    simp
  · intro C hnorm
    by_cases hC : 0 ≤ C
    · have h := jointMeasure31_univ_eq hC
      have h2 : ENNReal.ofReal (∫ p in rect, (p.1 / 5 + C * p.2) ∂volume) = 1 := by
        rw [← h]
        exact hnorm
      have hval : ∫ p in rect, (p.1 / 5 + C * p.2) ∂volume = 2 / 5 + 12 * C := by
        have h := integral_rect_linear 0 1 1 5 C (by norm_num) (by norm_num)
        have hRHS : (1 ^ 2 - (0 : ℝ) ^ 2) * (5 - 1) / 10 +
            C * (1 - 0) * (5 ^ 2 - 1 ^ 2) / 2 = 2 / 5 + 12 * C := by ring
        rw [hRHS] at h
        simpa [rect] using h
      rw [hval] at h2
      have hreal : 2 / 5 + 12 * C = 1 := ENNReal.ofReal_eq_one.mp h2
      linarith
    · have hCneg : C < 0 := lt_of_not_ge hC
      have hle : jointMeasure31 C Set.univ ≤ ENNReal.ofReal (2 / 5) := by
        rw [jointMeasure31, MeasureTheory.withDensity_apply' _ Set.univ, MeasureTheory.Measure.restrict_univ]
        calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (pdf31 C p) ∂volume
            ≤ ∫⁻ p : ℝ × ℝ,
                rect.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 / 5)) p ∂volume := by
              apply lintegral_mono
              intro p
              by_cases hp : p ∈ rect
              · have hmem : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ p.2 < 5 := by
                  simpa [rect, Set.mem_prod, Set.mem_Ioo, and_assoc] using hp
                have hp2pos : 0 < p.2 := by linarith [hmem.2.2.1]
                have hcp2neg : C * p.2 < 0 := mul_neg_of_neg_of_pos hCneg hp2pos
                have hpdf : pdf31 C p = p.1 / 5 + C * p.2 := by
                  rw [jointPDF31_eq_indicator C, Set.indicator_of_mem hp]
                have hnum : p.1 / 5 + C * p.2 ≤ p.1 / 5 := by linarith
                have hle' : ENNReal.ofReal (pdf31 C p) ≤
                    ENNReal.ofReal (p.1 / 5) := by
                  rw [hpdf]
                  exact ENNReal.ofReal_le_ofReal hnum
                simpa [Set.indicator_of_mem hp] using hle'
              · have hnot : ¬ (0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ p.2 < 5) := by
                  intro h
                  apply hp
                  simp only [rect, Set.mem_prod, Set.mem_Ioo]
                  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
                have hpdf0 : pdf31 C p = 0 := by
                  rw [jointPDF31_eq_indicator C, Set.indicator_of_notMem hp]
                simp [Set.indicator_of_notMem hp, hpdf0]
          _ = ∫⁻ p in rect, ENNReal.ofReal (p.1 / 5) ∂volume := by
              rw [MeasureTheory.lintegral_indicator measurableSet_rect]
          _ = ENNReal.ofReal (∫ p in rect, p.1 / 5 ∂volume) := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
              · change IntegrableOn (fun p : ℝ × ℝ => p.1 / 5) rect volume
                simpa [rect, mul_zero, add_zero] using integrableOn_rect_linear 0 1 1 5 0
              · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_rect] with p hp
                have hmem : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2 ∧ p.2 < 5 := by
                  simpa [rect, Set.mem_prod, Set.mem_Ioo, and_assoc] using hp
                exact div_nonneg hmem.1.le (by norm_num)
          _ = ENNReal.ofReal (2 / 5) := by
              have hval : ∫ p in rect, p.1 / 5 ∂volume = 2 / 5 := by
                have h := integral_rect_linear 0 1 1 5 0 (by norm_num) (by norm_num)
                norm_num at h
                simpa [rect] using h
              rw [hval]
      have hlt : ENNReal.ofReal (2 / 5) < (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      have hle' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / 5) := by
        rwa [hnorm] at hle
      exact absurd hle' (not_le.mpr hlt)

theorem p3_1_2 : p3_1_2_stmt := by
  intro hind
  let μ := jointMeasure31 (1 / 20)
  have hnonneg : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have hEq := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 : ℝ) 3)
    measurableSet_Ioo measurableSet_Ioo
  have hreal := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_mul] at hreal
  have hreal' : μ.real ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) ∩
        (fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) =
      μ.real ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)) *
        μ.real ((fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) := by
    simpa [μ, Measure.real_def] using hreal
  have hAmeas : MeasurableSet
      ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)) :=
    measurableSet_Ioo.preimage (by fun_prop)
  have hBmeas : MeasurableSet
      ((fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) :=
    measurableSet_Ioo.preimage (by fun_prop)
  have hABmeas : MeasurableSet
      ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) ∩
        (fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) := hAmeas.inter hBmeas
  have hA : μ.real ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)) = 2 / 5 := by
    dsimp [μ]
    rw [real_jointMeasure31_preimage_rect (1 / 20) hnonneg _ hAmeas]
    have hset : ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)) ∩ rect =
        Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 : ℝ) 5 := by
      ext p
      constructor
      · rintro ⟨⟨h0, h1⟩, ⟨⟨_, _⟩, ⟨h2, h3⟩⟩⟩
        exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
        exact ⟨⟨h0, h1⟩, ⟨⟨h0, by linarith⟩, ⟨h2, h3⟩⟩⟩
    rw [hset]
    have h := integral_rect_linear 0 (1 / 2) 1 5 (1 / 20) (by norm_num) (by norm_num)
    norm_num at h
    simpa using h
  have hB : μ.real ((fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) = 2 / 5 := by
    dsimp [μ]
    rw [real_jointMeasure31_preimage_rect (1 / 20) hnonneg _ hBmeas]
    have hset : ((fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) ∩ rect =
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 3 := by
      ext p
      constructor
      · rintro ⟨⟨h2, h3⟩, ⟨⟨h0, h1⟩, ⟨_, _⟩⟩⟩
        exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
        exact ⟨⟨h2, h3⟩, ⟨⟨h0, h1⟩, ⟨h2, by linarith⟩⟩⟩
    rw [hset]
    have h := integral_rect_linear 0 1 1 3 (1 / 20) (by norm_num) (by norm_num)
    norm_num at h
    simpa using h
  have hAB : μ.real ((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) ∩
        (fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3) = 3 / 20 := by
    dsimp [μ]
    rw [real_jointMeasure31_preimage_rect (1 / 20) hnonneg _ hABmeas]
    have hset : (((fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)) ∩
        ((fun p : ℝ × ℝ => p.2) ⁻¹' Set.Ioo (1 : ℝ) 3)) ∩ rect =
        Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 : ℝ) 3 := by
      ext p
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, _⟩
        exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
        exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩,
          ⟨⟨h0, by linarith⟩, ⟨h2, by linarith⟩⟩⟩
    rw [hset]
    have h := integral_rect_linear 0 (1 / 2) 1 3 (1 / 20) (by norm_num) (by norm_num)
    norm_num at h
    simpa using h
  rw [hA, hB, hAB] at hreal'
  norm_num at hreal'

theorem p3_1_3 : p3_1_3_stmt := by
  unfold p3_1_3_stmt
  let E : Set (ℝ × ℝ) := {p | p.1 + p.2 > 3}
  have hEmeas : MeasurableSet E := by
    have : E = (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioi 3 := rfl
    rw [this]
    exact measurableSet_Ioi.preimage (by fun_prop)
  have hnonneg : (0 : ℝ) ≤ 1 / 20 := by norm_num
  rw [real_jointMeasure31_preimage_rect (1 / 20) hnonneg E hEmeas]
  let Esub : Set (ℝ × ℝ) :=
    {p | 0 < p.1 ∧ p.1 < 1 ∧ 3 - p.1 < p.2 ∧ p.2 < 5}
  have hset : E ∩ rect = Esub := by
    ext p
    constructor
    · rintro ⟨hsum, hrect⟩
      have hsum' : p.1 + p.2 > 3 := hsum
      rcases hrect with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      refine ⟨h0, h1, ?_, h3⟩
      linarith
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨?_, ?_⟩
      · change p.1 + p.2 > 3
        linarith
      · exact ⟨⟨h0, by linarith⟩, ⟨by linarith, h3⟩⟩
  rw [hset]
  let f : ℝ × ℝ → ℝ := fun p => p.1 / 5 + (1 / 20 : ℝ) * p.2
  change ∫ p in Esub, f p ∂volume = 11 / 15
  have hEsub_meas : MeasurableSet Esub := by
    change MeasurableSet
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 3 - p.1 < p.2 ∧ p.2 < 5}
    measurability
  have hsub : Esub ⊆ rect := by
    intro p hp
    rcases hp with ⟨h0, h1, h2, h3⟩
    have h2' : 1 < p.2 := by
      have : 2 < 3 - p.1 := by linarith
      linarith
    exact ⟨⟨h0, h1⟩, ⟨h2', h3⟩⟩
  have hEint : IntegrableOn f Esub volume := by
    have h := (integrableOn_rect_linear 0 1 1 5 (1 / 20)).mono_set
      (by simpa [rect] using hsub)
    simpa [f] using h
  have hEint_prod : IntegrableOn f Esub ((volume : Measure ℝ).prod volume) := by
    have h := hEint
    rw [Measure.volume_eq_prod ℝ ℝ] at h
    exact h
  have hint_ind : Integrable (Esub.indicator f) ((volume : Measure ℝ).prod volume) :=
    (MeasureTheory.integrable_indicator_iff hEsub_meas).mpr hEint_prod
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, Esub.indicator f (x, y) ∂volume =
        if x ∈ Set.Ioo (0 : ℝ) 1 then
          ∫ y in Set.Ioo (3 - x) 5, f (x, y) ∂volume else 0 := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [if_pos hx]
      have hfun : (fun y : ℝ => Esub.indicator f (x, y)) =
          (Set.Ioo (3 - x) 5).indicator (fun y : ℝ => f (x, y)) := by
        funext y
        by_cases hy : y ∈ Set.Ioo (3 - x) 5
        · have hmem : (x, y) ∈ Esub := by
            refine ⟨hx.1, hx.2, hy.1, hy.2⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
        · have hnot : (x, y) ∉ Esub := by
            intro hmem
            exact hy ⟨hmem.2.2.1, hmem.2.2.2⟩
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
    · rw [if_neg hx]
      have hfun : (fun y : ℝ => Esub.indicator f (x, y)) = fun _ => 0 := by
        funext y
        have hnot : (x, y) ∉ Esub := by
          intro hmem
          exact hx ⟨hmem.1, hmem.2.1⟩
        simp [Set.indicator_of_notMem hnot]
      rw [hfun]
      simp
  have hinner_poly : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y in Set.Ioo (3 - x) 5, f (x, y) ∂volume =
        (7 * x ^ 2 + 22 * x + 16) / 40 := by
    intro x hx
    have hle : 3 - x ≤ 5 := by linarith [hx.1]
    rw [setIntegral_Ioo_eq_interval _ hle]
    have hf : (fun y : ℝ => f (x, y)) =
        fun y : ℝ => x / 5 + (1 / 20 : ℝ) * y := by
      funext y
      simp [f]
    have h1 : IntervalIntegrable (fun _ : ℝ => x / 5) volume (3 - x) 5 :=
      (continuous_const : Continuous fun _ : ℝ => x / 5).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y : ℝ => (1 / 20 : ℝ) * y)
        volume (3 - x) 5 :=
      ((continuous_const.mul continuous_id : Continuous fun y : ℝ => (1 / 20 : ℝ) * y)).intervalIntegrable _ _
    rw [hf, intervalIntegral.integral_add (f := fun _ : ℝ => x / 5)
        (g := fun y : ℝ => (1 / 20 : ℝ) * y) h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring
  have hpoly_int : ∫ x in Set.Ioo (0 : ℝ) 1,
        (∫ y in Set.Ioo (3 - x) 5, f (x, y) ∂volume) ∂volume =
      ∫ x in Set.Ioo (0 : ℝ) 1, (7 * x ^ 2 + 22 * x + 16) / 40 ∂volume := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact hinner_poly x hx
  have houter : ∫ x in Set.Ioo (0 : ℝ) 1,
        (7 * x ^ 2 + 22 * x + 16) / 40 ∂volume = 11 / 15 := by
    rw [setIntegral_Ioo_eq_interval _ zero_le_one]
    have hpoly : (fun x : ℝ => (7 * x ^ 2 + 22 * x + 16) / 40) =
        fun x : ℝ => (7 / 40 : ℝ) * x ^ 2 + (11 / 20 : ℝ) * x + (2 / 5 : ℝ) := by
      funext x
      ring
    have h1 : IntervalIntegrable (fun x : ℝ => (7 / 40 : ℝ) * x ^ 2) volume 0 1 :=
      ((by fun_prop : Continuous fun x : ℝ => (7 / 40 : ℝ) * x ^ 2)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ => (11 / 20 : ℝ) * x) volume 0 1 :=
      ((by fun_prop : Continuous fun x : ℝ => (11 / 20 : ℝ) * x)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun _ : ℝ => (2 / 5 : ℝ)) volume 0 1 :=
      (continuous_const : Continuous fun _ : ℝ => (2 / 5 : ℝ)).intervalIntegrable _ _
    rw [hpoly, intervalIntegral.integral_add
        (f := fun x : ℝ => (7 / 40 : ℝ) * x ^ 2 + (11 / 20 : ℝ) * x)
        (g := fun _ : ℝ => (2 / 5 : ℝ)) (h1.add h2) h3,
      intervalIntegral.integral_add (f := fun x : ℝ => (7 / 40 : ℝ) * x ^ 2)
        (g := fun x : ℝ => (11 / 20 : ℝ) * x) h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow 2, integral_id, intervalIntegral.integral_const]
    norm_num
  calc ∫ p in Esub, f p ∂volume
      = ∫ p : ℝ × ℝ, Esub.indicator f p ∂volume := by
          rw [MeasureTheory.integral_indicator hEsub_meas]
    _ = ∫ p : ℝ × ℝ, Esub.indicator f p ∂((volume : Measure ℝ).prod volume) := by
          rw [Measure.volume_eq_prod ℝ ℝ]
    _ = ∫ x : ℝ, ∫ y : ℝ, Esub.indicator f (x, y) ∂volume ∂volume := by
          rw [MeasureTheory.integral_prod _ hint_ind]
    _ = ∫ x : ℝ, (if x ∈ Set.Ioo (0 : ℝ) 1 then
          ∫ y in Set.Ioo (3 - x) 5, f (x, y) ∂volume else 0) ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hinner x
    _ = ∫ x in Set.Ioo (0 : ℝ) 1,
          (∫ y in Set.Ioo (3 - x) 5, f (x, y) ∂volume) ∂volume := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
          · simp [Set.indicator_of_mem hx, hx]
          · simp [Set.indicator_of_notMem hx, hx]
    _ = 11 / 15 := by
          rw [hpoly_int, houter]

theorem p3_1 : p3_1_stmt := ⟨p3_1_1, p3_1_2, p3_1_3⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_1
