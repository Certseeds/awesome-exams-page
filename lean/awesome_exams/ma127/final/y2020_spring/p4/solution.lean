module

public import awesome_exams.ma127.final.y2020_spring.p4.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p4

open MeasureTheory Set

public section

private def S4 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    q.2 ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6) ∧
      q.1 ∈ Set.Icc (1 + Real.sin q.2) (3 * Real.sin q.2)}

private lemma region4_measurable : MeasurableSet region4 := by
  have h1 : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 - 3 * p.2) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2 - (p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
  have hset : region4 =
      ((fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 - 3 * p.2) ⁻¹' Set.Iic 0) ∩
        ((fun p : ℝ × ℝ =>
          Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2 - (p.1 ^ 2 + p.2 ^ 2)) ⁻¹' Set.Iic 0) := by
    ext p
    simp [region4]
  rw [hset]
  exact (measurableSet_Iic.preimage h1.measurable).inter (measurableSet_Iic.preimage h2.measurable)

private lemma S4_measurable : MeasurableSet S4 := by
  have h1 : Continuous (fun q : ℝ × ℝ => q.2) := by fun_prop
  have h2 : Continuous (fun q : ℝ × ℝ => 1 + Real.sin q.2 - q.1) := by fun_prop
  have h3 : Continuous (fun q : ℝ × ℝ => q.1 - 3 * Real.sin q.2) := by fun_prop
  have hset : S4 =
      ((fun q : ℝ × ℝ => q.2) ⁻¹' Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) ∩
        (((fun q : ℝ × ℝ => 1 + Real.sin q.2 - q.1) ⁻¹' Set.Iic 0) ∩
          ((fun q : ℝ × ℝ => q.1 - 3 * Real.sin q.2) ⁻¹' Set.Iic 0)) := by
    ext q
    simp [S4, and_assoc]
  rw [hset]
  exact (measurableSet_Icc.preimage h1.measurable).inter
    ((measurableSet_Iic.preimage h2.measurable).inter (measurableSet_Iic.preimage h3.measurable))

private lemma half_le_sin_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (1 / 2 : ℝ) ≤ Real.sin θ ↔ θ ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hsin
    have hθpos : 0 < θ := by
      by_contra hle
      have hle' : θ ≤ 0 := le_of_not_gt hle
      have hneg : 0 ≤ -θ := by linarith
      have hlepi : -θ ≤ Real.pi := by linarith [hθ.1]
      have hsn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg hlepi
      rw [Real.sin_neg] at hsn
      linarith
    constructor
    · by_contra hlt
      have hlt' : θ < Real.pi / 6 := lt_of_not_ge hlt
      have hmono := Real.strictMonoOn_sin
        (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
        (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
        hlt'
      rw [Real.sin_pi_div_six] at hmono
      linarith
    · by_contra hgt
      have hgt' : 5 * Real.pi / 6 < θ := lt_of_not_ge hgt
      have hmono := Real.strictMonoOn_sin
        (show Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
          constructor <;> linarith [hθ.2])
        (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
        (by linarith)
      rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hmono
      linarith
  · intro hmem
    rcases le_total θ (Real.pi / 2) with hle | hge
    · have hmono := Real.strictMonoOn_sin.monotoneOn
        (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
        (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [hmem.1])
        hmem.1
      rwa [Real.sin_pi_div_six] at hmono
    · have hmono := Real.strictMonoOn_sin.monotoneOn
        (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
        (show Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
          constructor <;> linarith [hmem.2])
        (by linarith [hmem.2])
      rwa [Real.sin_pi_div_six, Real.sin_pi_sub] at hmono

private lemma region4_polar_mem {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ region4 ↔ q ∈ S4 := by
  have hqr : 0 < q.1 := hq.1
  have hqθ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
  rw [polarCoord_symm_apply]
  have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq q.2
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc
      (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [hcs, mul_one]
  have hsqrt : Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by
    rw [hsq, Real.sqrt_sq hqr.le]
  constructor
  · intro hmem
    rcases hmem with ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [hsq] at h1 h2
    rw [Real.sqrt_sq hqr.le] at h2
    have hr_le : q.1 ≤ 3 * Real.sin q.2 := by nlinarith [hqr, h1]
    have hr_ge : 1 + Real.sin q.2 ≤ q.1 := by nlinarith [hqr, h2]
    have hsin : (1 / 2 : ℝ) ≤ Real.sin q.2 := by linarith
    exact ⟨(half_le_sin_iff hqθ).mp hsin, ⟨hr_ge, hr_le⟩⟩
  · intro hmem
    rcases hmem with ⟨_, hr_ge, hr_le⟩
    change (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 3 * (q.1 * Real.sin q.2) ∧
      Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) + q.1 * Real.sin q.2 ≤
        (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
    rw [hsqrt, hsq]
    constructor <;> nlinarith [hqr, hr_ge, hr_le]

private lemma S4_subset_target : S4 ⊆ polarCoord.target := by
  intro q hq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqθ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hsin : (1 / 2 : ℝ) ≤ Real.sin q.2 := (half_le_sin_iff hqθ).mpr hq.1
  have hrpos : 0 < q.1 := by linarith [hq.2.1, hsin]
  exact ⟨hrpos, hqθ⟩

private lemma S4_subset_box :
    S4 ⊆ Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (Real.pi / 6) (5 * Real.pi / 6) := by
  intro q hq
  have hsin_le : Real.sin q.2 ≤ 1 := Real.sin_le_one q.2
  have hsin_ge : -1 ≤ Real.sin q.2 := Real.neg_one_le_sin q.2
  exact ⟨⟨by linarith [hq.2.1, hsin_ge], by linarith [hq.2.2, hsin_le]⟩, hq.1⟩

private lemma polarArea4_eq_iterated :
    polarArea4 =
      (1 / 2 : ℝ) * ∫ θ in (Real.pi / 6)..(5 * Real.pi / 6),
        ((3 * Real.sin θ) ^ 2 - (1 + Real.sin θ) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harea : polarArea4 = ∫ p in region4, (1 : ℝ) := by
    unfold polarArea4
    simp
  have hTmeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hpolar : (∫ p in region4, (1 : ℝ)) = ∫ q in S4, q.1 := by
    calc
      (∫ p in region4, (1 : ℝ))
          = ∫ p, region4.indicator (fun _ => (1 : ℝ)) p :=
            (integral_indicator region4_measurable).symm
      _ = ∫ q in polarCoord.target,
            q.1 • region4.indicator (fun _ => (1 : ℝ)) (polarCoord.symm q) :=
            (integral_comp_polarCoord_symm (region4.indicator (fun _ => (1 : ℝ)))).symm
      _ = ∫ q in polarCoord.target, S4.indicator (fun q : ℝ × ℝ => q.1) q := by
            apply setIntegral_congr_fun hTmeas
            intro q hq
            dsimp only
            by_cases hqS : q ∈ S4
            · have hmem : polarCoord.symm q ∈ region4 := (region4_polar_mem hq).mpr hqS
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hqS, smul_eq_mul, mul_one]
            · have hmem : polarCoord.symm q ∉ region4 :=
                fun h => hqS ((region4_polar_mem hq).mp h)
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqS, smul_zero]
      _ = ∫ q in polarCoord.target ∩ S4, q.1 := setIntegral_indicator S4_measurable
      _ = ∫ q in S4, q.1 := by rw [Set.inter_eq_right.mpr S4_subset_target]
  let g : ℝ × ℝ → ℝ := S4.indicator (fun q : ℝ × ℝ => q.1)
  have hbox_int : IntegrableOn g
      (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (Real.pi / 6) (5 * Real.pi / 6))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hcont : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
    exact (hcont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).indicator S4_measurable
  have hswap_int : IntegrableOn (g ∘ Prod.swap)
      (Set.Icc (Real.pi / 6) (5 * Real.pi / 6) ×ˢ Set.Icc (0 : ℝ) 3)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hbox_int.swap
  have hS4_to_iter : (∫ q in S4, q.1) =
      ∫ θ in Set.Icc (Real.pi / 6) (5 * Real.pi / 6),
        ∫ r in Set.Icc (0 : ℝ) 3, g (r, θ) := by
    calc
      (∫ q in S4, q.1)
          = ∫ q in (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) ∩ S4, q.1 := by
            rw [Set.inter_eq_right.mpr S4_subset_box]
      _ = ∫ q in Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (Real.pi / 6) (5 * Real.pi / 6), g q :=
            (setIntegral_indicator S4_measurable).symm
      _ = ∫ z in Set.Icc (Real.pi / 6) (5 * Real.pi / 6) ×ˢ Set.Icc (0 : ℝ) 3,
            (g ∘ Prod.swap) z := by
            rw [show (volume : Measure (ℝ × ℝ)) =
              (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
            exact (MeasureTheory.setIntegral_prod_swap
              (Set.Icc (0 : ℝ) 3) (Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) g).symm
      _ = ∫ θ in Set.Icc (Real.pi / 6) (5 * Real.pi / 6),
            ∫ r in Set.Icc (0 : ℝ) 3, g (r, θ) := by
            rw [show (volume : Measure (ℝ × ℝ)) =
              (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
            exact MeasureTheory.setIntegral_prod
              (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
              (f := g ∘ Prod.swap) hswap_int
  have hinner : ∀ θ ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6),
      (∫ r in Set.Icc (0 : ℝ) 3, g (r, θ)) =
        (1 / 2 : ℝ) * ((3 * Real.sin θ) ^ 2 - (1 + Real.sin θ) ^ 2) := by
    intro θ hθ
    have hθoo : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin θ := (half_le_sin_iff hθoo).mpr hθ
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hle : 1 + Real.sin θ ≤ 3 * Real.sin θ := by linarith
    have hfun : (fun r : ℝ => g (r, θ)) =
        (Set.Icc (1 + Real.sin θ) (3 * Real.sin θ)).indicator (fun r : ℝ => r) := by
      funext r
      by_cases hr : r ∈ Set.Icc (1 + Real.sin θ) (3 * Real.sin θ)
      · have hmem : (r, θ) ∈ S4 := ⟨hθ, hr⟩
        simp [g, hmem, hr]
      · have hmem : (r, θ) ∉ S4 := fun h => hr h.2
        simp [g, hmem, hr]
    rw [hfun, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Icc (0 : ℝ) 3 ∩ Set.Icc (1 + Real.sin θ) (3 * Real.sin θ) =
        Set.Icc (1 + Real.sin θ) (3 * Real.sin θ) := by
      apply Set.inter_eq_right.mpr
      intro r hr
      exact ⟨by linarith [hr.1, hsin_ge], by linarith [hr.2, hsin_le]⟩
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, integral_id]
    ring
  rw [harea, hpolar, hS4_to_iter, setIntegral_congr_fun measurableSet_Icc hinner,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : Real.pi / 6 ≤ 5 * Real.pi / 6),
    intervalIntegral.integral_const_mul]

private noncomputable def antideriv4 (θ : ℝ) : ℝ :=
  3 * θ - 2 * Real.sin (2 * θ) + 2 * Real.cos θ

private lemma integrand4_eq (θ : ℝ) :
    (3 * Real.sin θ) ^ 2 - (1 + Real.sin θ) ^ 2 =
      3 - 4 * Real.cos (2 * θ) - 2 * Real.sin θ := by
  have h := Real.cos_two_mul θ
  have h2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [h]
  nlinarith [h2]

private lemma antideriv4_hasDerivAt (θ : ℝ) :
    HasDerivAt antideriv4 (3 - 4 * Real.cos (2 * θ) - 2 * Real.sin θ) θ := by
  unfold antideriv4
  have hlin : HasDerivAt (fun s : ℝ => 3 * s) 3 θ := by
    simpa using (hasDerivAt_id θ).const_mul 3
  have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul 2
  have hsin2 : HasDerivAt (fun s : ℝ => Real.sin (2 * s))
      (Real.cos (2 * θ) * 2) θ := by
    have hcomp := (Real.hasDerivAt_sin (2 * θ)).comp θ h2s
    simpa [Function.comp_def, mul_comm] using hcomp
  have hcos : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin θ) θ :=
    Real.hasDerivAt_cos θ
  have h := (hlin.sub (hsin2.const_mul 2)).add (hcos.const_mul 2)
  convert h using 1
  ring

theorem p4 : p4_stmt := by
  unfold p4_stmt
  rw [polarArea4_eq_iterated]
  have hle : Real.pi / 6 ≤ 5 * Real.pi / 6 := by
    have := Real.pi_pos
    linarith
  have hcont : ContinuousOn antideriv4 (Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) := by
    unfold antideriv4
    fun_prop
  have hderiv : ∀ θ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6),
      HasDerivAt antideriv4 ((3 * Real.sin θ) ^ 2 - (1 + Real.sin θ) ^ 2) θ := by
    intro θ _
    rw [integrand4_eq θ]
    exact antideriv4_hasDerivAt θ
  have hint : IntervalIntegrable
      (fun θ : ℝ => (3 * Real.sin θ) ^ 2 - (1 + Real.sin θ) ^ 2) volume
      (Real.pi / 6) (5 * Real.pi / 6) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint]
  have hsin5 : Real.sin (5 * Real.pi / 3) = -Real.sin (Real.pi / 3) := by
    have h : (5 * Real.pi / 3 : ℝ) = -(Real.pi / 3) + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi, Real.sin_neg]
  have hcos5 : Real.cos (5 * Real.pi / 6) = -Real.cos (Real.pi / 6) := by
    have h : (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 := by ring
    rw [h, Real.cos_pi_sub]
  have hsin_cos : Real.sin (Real.pi / 3) = Real.cos (Real.pi / 6) := by
    have h := Real.sin_pi_div_two_sub (Real.pi / 6)
    have h' : Real.pi / 2 - Real.pi / 6 = Real.pi / 3 := by ring
    rwa [h'] at h
  unfold antideriv4
  have h2θa : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  have h2θb : 2 * (5 * Real.pi / 6) = 5 * Real.pi / 3 := by ring
  rw [h2θa, h2θb, hsin5, hcos5, hsin_cos]
  ring

end

end awesome_exams.ma127.final.y2020_spring.p4
