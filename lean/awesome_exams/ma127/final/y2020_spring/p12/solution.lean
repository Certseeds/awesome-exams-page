module

public import awesome_exams.ma127.final.y2020_spring.p12.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p12

open MeasureTheory

public section

private lemma divergence12_eq (p : P3) :
    divergence12 p = 2 * p 0 + 2 * p 1 + 2 * p 2 := by
  unfold divergence12 partialCoord12 vectorField12
  simp [Function.update]

private def divF21 (w : (ℝ × ℝ) × ℝ) : ℝ :=
  2 * w.1.1 + 2 * w.1.2 + 2 * w.2

private def disk12 : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ 4}

private def region12' : Set ((ℝ × ℝ) × ℝ) :=
  disk12 ×ˢ Set.Icc (0 : ℝ) 1

private noncomputable def splitP3 : P3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow))).trans
    MeasurableEquiv.prodComm

private lemma splitP3_measurePreserving :
    MeasurePreserving splitP3 volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)) volume volume := by
    rw [show (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume from
      Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from
      Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ)
      volume volume := by
    rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from
      Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    rw [show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from
      Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    exact Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

private lemma disk12_measurable : MeasurableSet disk12 := by
  have hcont : Continuous (fun xy : ℝ × ℝ => xy.1 ^ 2 + xy.2 ^ 2) := by fun_prop
  exact measurableSet_Iic.preimage hcont.measurable

private lemma region12_measurable : MeasurableSet region12 := by
  have h1 : Continuous (fun p : P3 => p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have h2 : Continuous (fun p : P3 => p 2) := by fun_prop
  have hset : region12 =
      ((fun p : P3 => p 0 ^ 2 + p 1 ^ 2) ⁻¹' Set.Iic 4) ∩
        ((fun p : P3 => p 2) ⁻¹' Set.Icc 0 1) := by
    ext p
    simp [region12]
  rw [hset]
  exact (measurableSet_Iic.preimage h1.measurable).inter (measurableSet_Icc.preimage h2.measurable)

private lemma region12'_measurable : MeasurableSet region12' :=
  disk12_measurable.prod measurableSet_Icc

private lemma disk12_polar_mem {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ disk12 ↔ q.1 ≤ 2 := by
  have hqr : 0 < q.1 := hq.1
  rw [polarCoord_symm_apply]
  have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq q.2
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc
      (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [hcs, mul_one]
  constructor
  · intro hmem
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 4 := hmem
    rw [hsq] at hmem'
    by_contra hle
    have hgt : 2 < q.1 := lt_of_not_ge hle
    nlinarith [hqr, hgt]
  · intro hle
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 4 := by
      rw [hsq]
      nlinarith [hqr, hle]
    simpa [disk12] using hmem'

private lemma div_innerZ (x y : ℝ) :
    (∫ z in Set.Icc (0 : ℝ) 1, (2 * x + 2 * y + 2 * z)) = 2 * x + 2 * y + 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h1 : IntervalIntegrable (fun _ : ℝ => 2 * x + 2 * y) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun z : ℝ => 2 * z) volume 0 1 :=
    (by fun_prop : Continuous fun z : ℝ => 2 * z).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma div_innerTheta (r : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r)) = 2 * Real.pi * r := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have h1 : IntervalIntegrable (fun θ : ℝ => 2 * r ^ 2 * (Real.cos θ + Real.sin θ)) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ =>
      2 * r ^ 2 * (Real.cos θ + Real.sin θ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => r) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have hc : IntervalIntegrable Real.cos volume (-Real.pi) Real.pi :=
    Real.continuous_cos.intervalIntegrable _ _
  have hs : IntervalIntegrable Real.sin volume (-Real.pi) Real.pi :=
    Real.continuous_sin.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc hs, integral_cos, integral_sin]
  simp only [Real.sin_pi, Real.sin_neg, Real.cos_pi, Real.cos_neg, smul_eq_mul]
  ring

private lemma divergenceIntegral12_eq : divergenceIntegral12 = 4 * Real.pi := by
  unfold divergenceIntegral12
  have hcongr : (∫ p in region12, divergence12 p) =
      ∫ p in region12, (2 * p 0 + 2 * p 1 + 2 * p 2) :=
    setIntegral_congr_fun region12_measurable (fun p _ => divergence12_eq p)
  rw [hcongr]
  have h3_to_21 : (∫ p in region12, (2 * p 0 + 2 * p 1 + 2 * p 2)) =
      ∫ w in region12', divF21 w := by
    calc
      (∫ p in region12, (2 * p 0 + 2 * p 1 + 2 * p 2))
          = ∫ p, region12.indicator (fun q : P3 => 2 * q 0 + 2 * q 1 + 2 * q 2) p :=
            (integral_indicator region12_measurable).symm
      _ = ∫ p, region12'.indicator divF21 (splitP3 p) := rfl
      _ = ∫ w, region12'.indicator divF21 w :=
            splitP3_measurePreserving.integral_comp' (g := region12'.indicator divF21)
      _ = ∫ w in region12', divF21 w := integral_indicator region12'_measurable
  have hF21_int : IntegrableOn divF21 region12'
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    have hcont : Continuous divF21 := by unfold divF21; fun_prop
    have hsub : region12' ⊆
        (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
      intro w hw
      have hsq : w.1.1 ^ 2 + w.1.2 ^ 2 ≤ 4 := hw.1
      have hx : w.1.1 ∈ Set.Icc (-2 : ℝ) 2 := by
        constructor <;> nlinarith [hsq, sq_nonneg w.1.2]
      have hy : w.1.2 ∈ Set.Icc (-2 : ℝ) 2 := by
        constructor <;> nlinarith [hsq, sq_nonneg w.1.1]
      exact ⟨⟨hx, hy⟩, hw.2⟩
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set hsub
  rw [h3_to_21, show (volume : Measure ((ℝ × ℝ) × ℝ)) =
      (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ) from Measure.volume_eq_prod (ℝ × ℝ) ℝ]
  unfold region12' at hF21_int ⊢
  rw [MeasureTheory.setIntegral_prod (f := divF21) hF21_int]
  have hinner : (∫ xy in disk12, ∫ z in Set.Icc (0 : ℝ) 1, divF21 (xy, z)) =
      ∫ xy in disk12, (2 * xy.1 + 2 * xy.2 + 1) := by
    refine setIntegral_congr_fun disk12_measurable (fun xy _ => ?_)
    exact div_innerZ xy.1 xy.2
  rw [hinner]
  let G : ℝ × ℝ → ℝ := fun xy => 2 * xy.1 + 2 * xy.2 + 1
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H : ℝ × ℝ → ℝ := fun q => 2 * q.1 ^ 2 * (Real.cos q.2 + Real.sin q.2) + q.1
  have hTmeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hSmeas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hSsubT : S ⊆ polarCoord.target := fun q hq => ⟨hq.1.1, hq.2⟩
  have hPolar : (∫ xy in disk12, G xy) = ∫ q in S, H q := by
    calc
      (∫ xy in disk12, G xy)
          = ∫ xy : ℝ × ℝ, disk12.indicator G xy := (integral_indicator disk12_measurable).symm
      _ = ∫ q in polarCoord.target, q.1 • disk12.indicator G (polarCoord.symm q) :=
            (integral_comp_polarCoord_symm (disk12.indicator G)).symm
      _ = ∫ q in polarCoord.target, S.indicator H q := by
            apply setIntegral_congr_fun hTmeas
            intro q hq
            dsimp only
            by_cases hr2 : q.1 ≤ 2
            · have hqS : q ∈ S := ⟨⟨hq.1, hr2⟩, hq.2⟩
              have hmem : polarCoord.symm q ∈ disk12 := (disk12_polar_mem hq).mpr hr2
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hqS, smul_eq_mul,
                polarCoord_symm_apply]
              dsimp only [G, H]
              ring
            · have hqS : q ∉ S := fun h => hr2 h.1.2
              have hmem : polarCoord.symm q ∉ disk12 :=
                fun h => hr2 ((disk12_polar_mem hq).mp h)
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqS, smul_zero]
      _ = ∫ q in polarCoord.target ∩ S, H q := setIntegral_indicator hSmeas
      _ = ∫ q in S, H q := by rw [Set.inter_eq_right.mpr hSsubT]
  rw [hPolar]
  have hHint : IntegrableOn H S ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hcont : Continuous H := by dsimp only [H]; fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).mono_set (fun q hq =>
        ⟨⟨hq.1.1.le, hq.1.2⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩)
  rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
  rw [MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := H) hHint]
  have hθ : (∫ r in Set.Ioc (0 : ℝ) 2, ∫ θ in Set.Ioo (-Real.pi) Real.pi, H (r, θ)) =
      ∫ r in Set.Ioc (0 : ℝ) 2, 2 * Real.pi * r := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun r _ => ?_)
    exact div_innerTheta r
  rw [hθ, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (fun r : ℝ => 2 * Real.pi * r) = fun r : ℝ => (2 * Real.pi) * r from rfl]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

private lemma cos_cos_sin_sin (r θ : ℝ) :
    Real.cos θ * (r * Real.cos θ) + Real.sin θ * (r * Real.sin θ) = r := by
  have h := Real.sin_sq_add_cos_sq θ
  calc
    Real.cos θ * (r * Real.cos θ) + Real.sin θ * (r * Real.sin θ)
        = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r := by
      have h' : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith
      rw [h', mul_one]

private lemma neg_cos_cos_sin_sin (r θ : ℝ) :
    -(r * Real.sin θ * Real.sin θ) - r * Real.cos θ * Real.cos θ = -r := by
  have h := Real.sin_sq_add_cos_sq θ
  calc
    -(r * Real.sin θ * Real.sin θ) - r * Real.cos θ * Real.cos θ
        = -r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = -r := by
      have h' : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := h
      rw [h', mul_one]

private lemma sidePartialFirst (θ z : ℝ) :
    partialFirst12 sideParam12 θ z = ![-2 * Real.sin θ, 2 * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 sideParam12 <;> simp

private lemma sidePartialSecond (θ z : ℝ) :
    partialSecond12 sideParam12 θ z = ![0, 0, 1] := by
  funext i
  fin_cases i <;> unfold partialSecond12 sideParam12 <;> simp

private lemma sideCross (θ z : ℝ) :
    cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z) =
      ![2 * Real.cos θ, 2 * Real.sin θ, 0] := by
  rw [sidePartialFirst θ z, sidePartialSecond θ z]
  simp [cross3]

private lemma topPartialFirst (r θ : ℝ) :
    partialFirst12 topParam12 r θ = ![Real.cos θ, Real.sin θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 topParam12 <;> simp

private lemma topPartialSecond (r θ : ℝ) :
    partialSecond12 topParam12 r θ = ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialSecond12 topParam12 <;> simp

private lemma topCross (r θ : ℝ) :
    cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ) =
      ![0, 0, r] := by
  rw [topPartialFirst r θ, topPartialSecond r θ]
  funext i
  fin_cases i
  · simp [cross3]
  · simp [cross3]
  · simp only [cross3, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, mul_neg,
      sub_neg_eq_add, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact cos_cos_sin_sin r θ

private lemma bottomPartialFirst (θ r : ℝ) :
    partialFirst12 bottomParam12 θ r = ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 bottomParam12 <;> simp

private lemma bottomPartialSecond (θ r : ℝ) :
    partialSecond12 bottomParam12 θ r = ![Real.cos θ, Real.sin θ, 0] := by
  funext i
  fin_cases i <;> unfold partialSecond12 bottomParam12 <;> simp

private lemma bottomCross (θ r : ℝ) :
    cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r) =
      ![0, 0, -r] := by
  rw [bottomPartialFirst θ r, bottomPartialSecond θ r]
  funext i
  fin_cases i
  · simp [cross3]
  · simp [cross3]
  · simp only [cross3, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val]
    exact neg_cos_cos_sin_sin r θ

private lemma sideIntegrand (θ z : ℝ) :
    dot3 (vectorField12 (sideParam12 θ z))
        (cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z)) =
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3 := by
  rw [sideCross θ z]
  simp [sideParam12, vectorField12, dot3]
  ring

private lemma topIntegrand (r θ : ℝ) :
    dot3 (vectorField12 (topParam12 r θ))
        (cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ)) = r := by
  rw [topCross r θ]
  simp [topParam12, vectorField12, dot3]

private lemma bottomIntegrand (θ r : ℝ) :
    dot3 (vectorField12 (bottomParam12 θ r))
        (cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r)) = 0 := by
  rw [bottomCross θ r]
  simp [bottomParam12, vectorField12, dot3]

private lemma cos3_sin3_integral :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) = 0 := by
  have hc : IntervalIntegrable (fun θ : ℝ => 8 * Real.cos θ ^ 3) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs : IntervalIntegrable (fun θ : ℝ => 8 * Real.sin θ ^ 3) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hcos3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3) = 0 := by
    rw [integral_cos_pow 1]
    simp [Real.sin_two_pi, Real.cos_two_pi, integral_cos]
  have hsin3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3) = 0 := by
    rw [integral_sin_pow 1]
    simp [Real.sin_two_pi, Real.cos_two_pi, integral_sin]
  rw [hcos3, hsin3]
  ring

private lemma sideFlux12_eq : sideFlux12 = 0 := by
  unfold sideFlux12
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        dot3 (vectorField12 (sideParam12 θ z))
          (cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro z _
    exact sideIntegrand θ z
  rw [hstep]
  have hinner : ∀ θ : ℝ, (∫ z in (0 : ℝ)..1,
      (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3)) =
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3 := by
    intro θ
    rw [intervalIntegral.integral_const]
    norm_num
  have hstep2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hstep2, cos3_sin3_integral]

private lemma topFlux12_eq : topFlux12 = 4 * Real.pi := by
  unfold topFlux12
  have hstep : (∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        dot3 (vectorField12 (topParam12 r θ))
          (cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ))) =
      ∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), r := by
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro θ _
    exact topIntegrand r θ
  rw [hstep]
  have hinner : ∀ r : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi), r) = 2 * Real.pi * r := by
    intro r
    rw [intervalIntegral.integral_const]
    simp
  have hstep2 : (∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), r) =
      ∫ r in (0 : ℝ)..2, 2 * Real.pi * r := by
    apply intervalIntegral.integral_congr
    intro r _
    exact hinner r
  rw [hstep2]
  rw [show (fun r : ℝ => 2 * Real.pi * r) = fun r : ℝ => (2 * Real.pi) * r from rfl]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

private lemma bottomFlux12_eq : bottomFlux12 = 0 := by
  unfold bottomFlux12
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
        dot3 (vectorField12 (bottomParam12 θ r))
          (cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro r _
    exact bottomIntegrand θ r
  rw [hstep]
  simp

theorem p12 : p12_stmt := by
  unfold p12_stmt
  constructor
  · exact divergenceIntegral12_eq
  · unfold boundaryFlux12
    rw [sideFlux12_eq, topFlux12_eq, bottomFlux12_eq]
    norm_num

end

end awesome_exams.ma127.final.y2020_spring.p12
