module

public import awesome_exams.ma127.final.y2020_spring.p9.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p9

open MeasureTheory Set

public section

private noncomputable def F3 (p : P3) : ℝ :=
  p 2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)

private noncomputable def F21 (w : (ℝ × ℝ) × ℝ) : ℝ :=
  w.2 * Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2 + w.2 ^ 2)

private def region9' : Set ((ℝ × ℝ) × ℝ) :=
  {w : (ℝ × ℝ) × ℝ | Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2) ≤ w.2 ∧ w.2 ≤ 1}

private def disk0 : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ 1}

private noncomputable def splitP3 : P3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow))).trans
    MeasurableEquiv.prodComm

private lemma splitP3_apply (p : P3) : splitP3 p = ((p 0, p 1), p 2) := by
  rfl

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

private lemma region9_measurable : MeasurableSet region9 := by
  have h1 : Continuous (fun p : P3 => Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - p 2) := by fun_prop
  have h2 : Continuous (fun p : P3 => p 2) := by fun_prop
  have hset : region9 =
      ((fun p : P3 => Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - p 2) ⁻¹' Set.Iic 0) ∩
        ((fun p : P3 => p 2) ⁻¹' Set.Iic 1) := by
    ext p
    simp [region9]
  rw [hset]
  exact (measurableSet_Iic.preimage h1.measurable).inter (measurableSet_Iic.preimage h2.measurable)

private lemma region9'_measurable : MeasurableSet region9' := by
  have h1 : Continuous (fun w : (ℝ × ℝ) × ℝ => Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2) - w.2) := by
    fun_prop
  have h2 : Continuous (fun w : (ℝ × ℝ) × ℝ => w.2) := by fun_prop
  have hset : region9' =
      ((fun w : (ℝ × ℝ) × ℝ => Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2) - w.2) ⁻¹' Set.Iic 0) ∩
        ((fun w : (ℝ × ℝ) × ℝ => w.2) ⁻¹' Set.Iic 1) := by
    ext w
    simp [region9']
  rw [hset]
  exact (measurableSet_Iic.preimage h1.measurable).inter (measurableSet_Iic.preimage h2.measurable)

private lemma region9'_subset_box :
    region9' ⊆ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro w hw
  have hsqrt0 : 0 ≤ Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2) := Real.sqrt_nonneg _
  have hz0 : 0 ≤ w.2 := le_trans hsqrt0 hw.1
  have hz1 : w.2 ≤ 1 := hw.2
  have hsq_le : w.1.1 ^ 2 + w.1.2 ^ 2 ≤ 1 := by
    have hle1 : Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2) ≤ 1 := le_trans hw.1 hz1
    have hpow := pow_le_pow_left₀ hsqrt0 hle1 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ w.1.1 ^ 2 + w.1.2 ^ 2)] at hpow
    linarith
  have hx : w.1.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one w.1.1).mp (by nlinarith [sq_nonneg w.1.2]))
  have hy : w.1.2 ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one w.1.2).mp (by nlinarith [sq_nonneg w.1.1]))
  exact ⟨⟨hx, hy⟩, ⟨hz0, hz1⟩⟩

private lemma rpow_three_half_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.rpow_div_two_eq_sqrt (3 : ℝ) hx]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ 2 * Real.sqrt x := by ring
    _ = x * Real.sqrt x := by rw [Real.sq_sqrt hx]

private lemma rpow_five_half_two :
    (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
  rw [Real.rpow_div_two_eq_sqrt (5 : ℝ) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    (Real.sqrt 2) ^ 5 = ((Real.sqrt 2) ^ 2) ^ 2 * Real.sqrt 2 := by ring
    _ = 4 * Real.sqrt 2 := by rw [hsq]; ring

private lemma sqrt_two_mul_sq (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (2 * r ^ 2) = Real.sqrt 2 * r := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (r ^ 2), Real.sqrt_sq hr]

private lemma primZ_hasDerivAt (r z : ℝ) (hpos : 0 < r ^ 2 + z ^ 2) :
    HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * (r ^ 2 + s ^ 2) ^ (3 / 2 : ℝ))
      (z * Real.sqrt (r ^ 2 + z ^ 2)) z := by
  have hbase : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) (2 * z) z := by
    have h := (hasDerivAt_pow 2 z).const_add (r ^ 2)
    convert h using 1
    ring
  have hrpow : HasDerivAt (fun s : ℝ => (r ^ 2 + s ^ 2) ^ (3 / 2 : ℝ))
      ((2 * z) * (3 / 2 : ℝ) * (r ^ 2 + z ^ 2) ^ ((3 / 2 : ℝ) - 1)) z :=
    hbase.rpow_const (Or.inl hpos.ne')
  have h := hrpow.const_mul (1 / 3 : ℝ)
  convert h using 1
  have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  ring

private lemma inner_z_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ z in r..1, z * Real.sqrt (r ^ 2 + z ^ 2) * r) =
      (1 / 3 : ℝ) * (r * ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1)) -
        2 * Real.sqrt 2 * r ^ 4) := by
  have hcongr : (fun z : ℝ => z * Real.sqrt (r ^ 2 + z ^ 2) * r) =
      fun z : ℝ => r * (z * Real.sqrt (r ^ 2 + z ^ 2)) := by
    funext z
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (fun s : ℝ => (1 / 3 : ℝ) * (r ^ 2 + s ^ 2) ^ (3 / 2 : ℝ))
      (Set.Icc r 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const ?_ ?_
    · fun_prop
    · intro s _
      exact Or.inr (by norm_num)
  have hderiv : ∀ s ∈ Set.Ioo r 1,
      HasDerivAt (fun t : ℝ => (1 / 3 : ℝ) * (r ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))
        (s * Real.sqrt (r ^ 2 + s ^ 2)) s := by
    intro s hs
    have hspos : 0 < s := lt_of_le_of_lt hr0 hs.1
    have hpos : 0 < r ^ 2 + s ^ 2 := by nlinarith [sq_pos_of_pos hspos, sq_nonneg r]
    exact primZ_hasDerivAt r s hpos
  have hint : IntervalIntegrable (fun s : ℝ => s * Real.sqrt (r ^ 2 + s ^ 2)) volume r 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1 hcont hderiv hint
  rw [hFTC]
  have h1 : (1 / 3 : ℝ) * (r ^ 2 + 1 ^ 2) ^ (3 / 2 : ℝ) =
      (1 / 3 : ℝ) * ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1)) := by
    rw [show r ^ 2 + (1 : ℝ) ^ 2 = r ^ 2 + 1 by ring]
    rw [rpow_three_half_eq_mul_sqrt (by nlinarith [sq_nonneg r])]
  have h2 : (1 / 3 : ℝ) * (r ^ 2 + r ^ 2) ^ (3 / 2 : ℝ) =
      (1 / 3 : ℝ) * (2 * Real.sqrt 2 * r ^ 3) := by
    have harg : r ^ 2 + r ^ 2 = 2 * r ^ 2 := by ring
    have hnonneg : 0 ≤ 2 * r ^ 2 := by positivity
    rw [harg, rpow_three_half_eq_mul_sqrt hnonneg, sqrt_two_mul_sq r hr0]
    ring
  rw [h1, h2]
  ring

private lemma primR_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / 15 : ℝ) * (s ^ 2 + 1) ^ (5 / 2 : ℝ) -
        (2 * Real.sqrt 2 / 15 : ℝ) * s ^ 5)
      ((1 / 3 : ℝ) * (r * ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1)) -
        2 * Real.sqrt 2 * r ^ 4)) r := by
  have hbase : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * r) r := by
    have h := (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    convert h using 1
    · funext s
      ring
    · norm_num
  have hpos : 0 < r ^ 2 + 1 := by nlinarith [sq_nonneg r]
  have hrpow : HasDerivAt (fun s : ℝ => (s ^ 2 + 1) ^ (5 / 2 : ℝ))
      ((2 * r) * (5 / 2 : ℝ) * (r ^ 2 + 1) ^ ((5 / 2 : ℝ) - 1)) r :=
    hbase.rpow_const (Or.inl hpos.ne')
  have hA := hrpow.const_mul (1 / 15 : ℝ)
  have hpow5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * r ^ 4) r := by
    have h := hasDerivAt_pow 5 r
    convert h using 1
  have hB := hpow5.const_mul ((2 * Real.sqrt 2 / 15 : ℝ))
  have h := hA.sub hB
  convert h using 1
  have hexp : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  rw [hexp, rpow_three_half_eq_mul_sqrt (by nlinarith [sq_nonneg r])]
  ring

private lemma outer_r_eq :
    (∫ r in (0 : ℝ)..1, (1 / 3 : ℝ) * (r * ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1)) -
        2 * Real.sqrt 2 * r ^ 4)) =
      (2 * Real.sqrt 2 - 1) / 15 := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hcont : ContinuousOn (fun s : ℝ => (1 / 15 : ℝ) * (s ^ 2 + 1) ^ (5 / 2 : ℝ) -
      (2 * Real.sqrt 2 / 15 : ℝ) * s ^ 5) (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.rpow_const ?_ ?_
      · fun_prop
      · intro s _
        exact Or.inr (by norm_num)
    · fun_prop
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 / 15 : ℝ) * (t ^ 2 + 1) ^ (5 / 2 : ℝ) -
        (2 * Real.sqrt 2 / 15 : ℝ) * t ^ 5)
        ((1 / 3 : ℝ) * (s * ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1)) -
          2 * Real.sqrt 2 * s ^ 4)) s := by
    intro s _
    exact primR_hasDerivAt s
  have hint : IntervalIntegrable
      (fun s : ℝ => (1 / 3 : ℝ) * (s * ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1)) -
        2 * Real.sqrt 2 * s ^ 4)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint]
  have hval1 : (1 / 15 : ℝ) * ((1 : ℝ) ^ 2 + 1) ^ (5 / 2 : ℝ) -
      (2 * Real.sqrt 2 / 15 : ℝ) * (1 : ℝ) ^ 5 = (4 * Real.sqrt 2) / 15 -
        2 * Real.sqrt 2 / 15 := by
    have h2 : ((1 : ℝ) ^ 2 + 1) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
      rw [show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
      exact rpow_five_half_two
    rw [h2]
    ring
  have hval0 : (1 / 15 : ℝ) * ((0 : ℝ) ^ 2 + 1) ^ (5 / 2 : ℝ) -
      (2 * Real.sqrt 2 / 15 : ℝ) * (0 : ℝ) ^ 5 = 1 / 15 := by
    norm_num
  rw [hval1, hval0]
  ring

private lemma disk0_polar_mem {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ disk0 ↔ q.1 ≤ 1 := by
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
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 1 := hmem
    rw [hsq] at hmem'
    by_contra hle
    have hgt : 1 < q.1 := lt_of_not_ge hle
    nlinarith [hqr, hgt]
  · intro hle
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 1 := by
      rw [hsq]
      nlinarith [hqr, hle]
    simpa [disk0] using hmem'

theorem p9 : p9_stmt := by
  unfold p9_stmt tripleIntegral9
  change (∫ p in region9, F3 p) = 2 * Real.pi * (2 * Real.sqrt 2 - 1) / 15
  have h3_to_21 : (∫ p in region9, F3 p) = ∫ w, region9'.indicator F21 w := by
    calc
      (∫ p in region9, F3 p)
          = ∫ p, region9.indicator F3 p := (integral_indicator region9_measurable).symm
      _ = ∫ p, region9'.indicator F21 (splitP3 p) := rfl
      _ = ∫ w, region9'.indicator F21 w :=
            splitP3_measurePreserving.integral_comp' (g := region9'.indicator F21)
  have hF21_int : Integrable (region9'.indicator F21)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    have hcont : Continuous F21 := by
      unfold F21
      fun_prop
    have hbox : IntegrableOn F21
        ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hcont.continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    exact (integrable_indicator_iff region9'_measurable).mpr (hbox.mono_set region9'_subset_box)
  let G : ℝ × ℝ → ℝ := fun xy =>
    ∫ z in (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2))..1,
      z * Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2 + z ^ 2)
  have hFubini : (∫ w, region9'.indicator F21 w) = ∫ xy : ℝ × ℝ, disk0.indicator G xy := by
    rw [show (volume : Measure ((ℝ × ℝ) × ℝ)) =
      (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ) from Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    rw [MeasureTheory.integral_prod (f := region9'.indicator F21) hF21_int]
    congr 1
    funext xy
    by_cases hxy : xy ∈ disk0
    · have hle : Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) ≤ 1 := by
        have h1 : xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 := hxy
        calc
          Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
          _ = 1 := by simp
      have hind : (fun z : ℝ => region9'.indicator F21 (xy, z)) =
          (Set.Icc (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) 1).indicator
            (fun z : ℝ => z * Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2 + z ^ 2)) := by
        funext z
        by_cases hz : z ∈ Set.Icc (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) 1
        · have hmem : (xy, z) ∈ region9' := hz
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
          rfl
        · have hmem : (xy, z) ∉ region9' := hz
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle, Set.indicator_of_mem hxy]
    · have hgt : 1 < Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) := by
        have h1 : 1 < xy.1 ^ 2 + xy.2 ^ 2 := lt_of_not_ge hxy
        calc
          (1 : ℝ) = Real.sqrt 1 := by simp
          _ < Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) h1
      have hzero : (fun z : ℝ => region9'.indicator F21 (xy, z)) = fun _ => 0 := by
        funext z
        have hmem : (xy, z) ∉ region9' := by
          rintro ⟨h1, h2⟩
          dsimp only at h1 h2
          linarith
        rw [Set.indicator_of_notMem hmem]
      rw [hzero, integral_zero, Set.indicator_of_notMem hxy]
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H : ℝ → ℝ := fun r =>
    (1 / 3 : ℝ) * (r * ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1)) - 2 * Real.sqrt 2 * r ^ 4)
  have hTmeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hSmeas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hSsubT : S ⊆ polarCoord.target := fun q hq => ⟨hq.1.1, hq.2⟩
  have hPolar : (∫ xy : ℝ × ℝ, disk0.indicator G xy) = ∫ q in S, H q.1 := by
    calc
      (∫ xy : ℝ × ℝ, disk0.indicator G xy)
          = ∫ q in polarCoord.target, q.1 • disk0.indicator G (polarCoord.symm q) :=
            (integral_comp_polarCoord_symm (disk0.indicator G)).symm
      _ = ∫ q in polarCoord.target, S.indicator (fun q : ℝ × ℝ => H q.1) q := by
            apply setIntegral_congr_fun hTmeas
            intro q hq
            dsimp only
            by_cases hr1 : q.1 ≤ 1
            · have hqS : q ∈ S := ⟨⟨hq.1, hr1⟩, hq.2⟩
              have hmem : polarCoord.symm q ∈ disk0 := (disk0_polar_mem hq).mpr hr1
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hqS, smul_eq_mul]
              have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := by
                rw [add_comm]
                exact Real.sin_sq_add_cos_sq q.2
              have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
                calc
                  (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
                      = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
                  _ = q.1 ^ 2 := by rw [hcs, mul_one]
              have hGval : q.1 * G (polarCoord.symm q) =
                  ∫ z in q.1..1, z * Real.sqrt (q.1 ^ 2 + z ^ 2) * q.1 := by
                dsimp only [G]
                rw [polarCoord_symm_apply]
                dsimp only
                rw [hsq, Real.sqrt_sq hq.1.le, ← intervalIntegral.integral_const_mul]
                apply intervalIntegral.integral_congr
                intro z _
                ring
              rw [hGval]
              exact inner_z_eq q.1 hq.1.le hr1
            · have hqS : q ∉ S := fun h => hr1 h.1.2
              have hmem : polarCoord.symm q ∉ disk0 :=
                fun h => hr1 ((disk0_polar_mem hq).mp h)
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqS, smul_zero]
      _ = ∫ q in polarCoord.target ∩ S, H q.1 := setIntegral_indicator hSmeas
      _ = ∫ q in S, H q.1 := by rw [Set.inter_eq_right.mpr hSsubT]
  have hHint : IntegrableOn (fun q : ℝ × ℝ => H q.1) S
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hcont : Continuous (fun q : ℝ × ℝ => H q.1) := by
      dsimp only [H]
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).mono_set (by
        intro q hq
        exact ⟨⟨hq.1.1.le, hq.1.2⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩)
  rw [h3_to_21, hFubini, hPolar]
  rw [show (volume : Measure (ℝ × ℝ)) =
    (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
  rw [MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun q : ℝ × ℝ => H q.1) hHint]
  have hθ : ∀ r : ℝ, (∫ _ in Set.Ioo (-Real.pi) Real.pi, H r) = (2 * Real.pi) * H r := by
    intro r
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  simp_rw [hθ]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, outer_r_eq]
  ring

end

end awesome_exams.ma127.final.y2020_spring.p9
