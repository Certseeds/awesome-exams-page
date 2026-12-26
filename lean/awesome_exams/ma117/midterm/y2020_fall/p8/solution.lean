module

public import awesome_exams.ma117.midterm.y2020_fall.p8.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace awesome_exams.ma117.midterm.y2020_fall.p8

public section

private def reorderFun : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) :=
  fun p => (p.1.1, (p.2, p.1.2))

private lemma reorder_measurePreserving :
    MeasurePreserving reorderFun (volume : Measure ((ℝ × ℝ) × ℝ))
      (volume : Measure (ℝ × (ℝ × ℝ))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ))
      (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    volume_preserving_prodAssoc
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    have h : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      have h2 := Measure.measurePreserving_swap (α := ℝ) (β := ℝ)
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      convert h2 using 1
    refine MeasurePreserving.congr h ?_ ?_
    · exact MeasurableEquiv.prodComm.measurable
    · exact Filter.Eventually.of_forall (fun q => by simp [MeasurableEquiv.prodComm])
  have h2 : MeasurePreserving (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.swap))
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    have h := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)) hswap
    convert h using 1
    · funext q; rfl
  have hcomp : MeasurePreserving ((fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.swap)) ∘
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ)))
      (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    MeasurePreserving.comp h2 h1
  convert hcomp using 1
  funext p
  rcases p with ⟨⟨X, Z⟩, Y⟩
  rfl

private lemma lintegral_Icc_ofReal {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint : IntegrableOn f (Icc a b) volume := hf.integrableOn_Icc
  have hnn' : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hnn x hx
  have hInt : (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  rw [hInt]
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma region8_measurable : MeasurableSet region8 := by
  have hf : Measurable fun x : ℝ => 2 * x - 1 := by fun_prop
  have hg : Measurable fun x : ℝ => Real.sqrt x := by fun_prop
  have h := measurableSet_region_between_cc (α := ℝ) (s := Icc (0 : ℝ) 1) hf hg
    measurableSet_Icc
  simpa only [region8, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc] using h

private lemma revolveXNeg1_measurable : MeasurableSet (revolveXNeg1 region8) := by
  unfold revolveXNeg1
  exact region8_measurable.preimage (by fun_prop)

private noncomputable def g8 (r : ℝ) : ENNReal :=
  if 1 ≤ r ∧ r ≤ 2 then ENNReal.ofReal (Real.sqrt (r - 1) - (2 * r - 3)) else 0

private noncomputable def f8 (p : ℝ × ℝ) : ENNReal :=
  g8 (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

private noncomputable def polarK8 (r : ℝ) : ENNReal :=
  if 1 ≤ r ∧ r ≤ 2 then ENNReal.ofReal (r * (Real.sqrt (r - 1) - (2 * r - 3))) else 0

private lemma polarK8_measurable : Measurable polarK8 := by
  unfold polarK8
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · fun_prop
  · fun_prop

private lemma section8 (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' (reorderFun ⁻¹' revolveXNeg1 region8))
      = g8 (Real.sqrt ((p.1 + 1) ^ 2 + p.2 ^ 2)) := by
  set r : ℝ := Real.sqrt ((p.1 + 1) ^ 2 + p.2 ^ 2) with hrdef
  by_cases hr : 1 ≤ r ∧ r ≤ 2
  · have hset : Prod.mk p ⁻¹' (reorderFun ⁻¹' revolveXNeg1 region8)
        = Icc (2 * r - 3) (Real.sqrt (r - 1)) := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_Icc, reorderFun, revolveXNeg1, region8,
        Set.mem_ofPred_eq]
      rw [← hrdef]
      constructor
      · rintro ⟨_, _, h2, h3⟩
        constructor
        · linarith
        · rwa [show -1 + r = r - 1 by ring] at h3
      · rintro ⟨h2, h3⟩
        refine ⟨by linarith [hr.1], by linarith [hr.2], by linarith, ?_⟩
        rwa [show -1 + r = r - 1 by ring]
    rw [hset, Real.volume_Icc]
    have hval : Real.sqrt (r - 1) - (2 * r - 3) = Real.sqrt (r - 1) - (2 * r - 3) := rfl
    simp [g8, hr]
  · have hset : Prod.mk p ⁻¹' (reorderFun ⁻¹' revolveXNeg1 region8) = ∅ := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, reorderFun, revolveXNeg1, region8,
        Set.mem_ofPred_eq, iff_false]
      rw [← hrdef]
      rintro ⟨h0, h1, _, _⟩
      apply hr
      constructor <;> linarith
    rw [hset, measure_empty]
    simp [g8, hr]

private lemma integral_sqrt_part :
    (∫ r in (1 : ℝ)..2, r * Real.sqrt (r - 1)) = 16 / 15 := by
  have hderiv : ∀ r ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun r : ℝ => r - 1) 1 r := by
    intro r _
    simpa using (hasDerivAt_id' (x := r)).sub_const 1
  have h'cont : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (uIcc (1 : ℝ) 2) := continuousOn_const
  have hg : Continuous (fun u : ℝ => (u + 1) * Real.sqrt u) := by fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a := (1 : ℝ)) (b := 2)
    (f := fun r : ℝ => r - 1) (f' := fun _ : ℝ => (1 : ℝ))
    (g := fun u : ℝ => (u + 1) * Real.sqrt u) hderiv h'cont hg
  simp only [Function.comp_apply, mul_one, sub_self, sub_add_cancel] at h
  have hderiv2 : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ 2) (2 * x) x := by
    intro x _
    simpa using hasDerivAt_pow 2 x
  have h'cont2 : ContinuousOn (fun x : ℝ => 2 * x) (uIcc (0 : ℝ) 1) := by fun_prop
  have hg2 : Continuous (fun u : ℝ => (u + 1) * Real.sqrt u) := by fun_prop
  have h2 := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (f := fun v : ℝ => v ^ 2) (f' := fun v : ℝ => 2 * v)
    (g := fun u : ℝ => (u + 1) * Real.sqrt u) hderiv2 h'cont2 hg2
  simp only [Function.comp_apply] at h2
  norm_num at h2
  have hcongr : EqOn (fun v : ℝ => ((v ^ 2 + 1) * Real.sqrt (v ^ 2)) * (2 * v))
      (fun v : ℝ => 2 * v ^ 4 + 2 * v ^ 2) (uIcc (0 : ℝ) 1) := by
    intro v hv
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    change ((v ^ 2 + 1) * Real.sqrt (v ^ 2)) * (2 * v) = 2 * v ^ 4 + 2 * v ^ 2
    rw [Real.sqrt_sq hv.1]
    ring
  have h2' := intervalIntegral.integral_congr (μ := volume) hcongr
  rw [h2'] at h2
  have hint1 : IntervalIntegrable (fun v : ℝ => 2 * v ^ 4) volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous (fun v : ℝ => 2 * v ^ 4)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun v : ℝ => 2 * v ^ 2) volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous (fun v : ℝ => 2 * v ^ 2)).intervalIntegrable _ _
  have hpoly : (∫ v in (0 : ℝ)..1, (2 * v ^ 4 + 2 * v ^ 2)) = 16 / 15 := by
    rw [intervalIntegral.integral_add hint1 hint2]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hg_int : (∫ u in (0 : ℝ)..1, (u + 1) * Real.sqrt u) = 16 / 15 := by
    rw [← h2, hpoly]
  norm_num at h
  rw [hg_int] at h
  exact h

private lemma integral_linear_part :
    (∫ r in (1 : ℝ)..2, r * (2 * r - 3)) = 1 / 6 := by
  have hderiv : ∀ r ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun r : ℝ => (2 / 3) * r ^ 3 - (3 / 2) * r ^ 2) (r * (2 * r - 3)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => (2 / 3) * r ^ 3) ((2 / 3) * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => (3 / 2) * r ^ 2) ((3 / 2) * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (3 / 2 : ℝ)
    have hd := h1.sub h2
    convert hd using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ => r * (2 * r - 3)) volume (1 : ℝ) 2 :=
    (by fun_prop : Continuous (fun r : ℝ => r * (2 * r - 3))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_g8 :
    (∫ r in (1 : ℝ)..2, r * (Real.sqrt (r - 1) - (2 * r - 3))) = 9 / 10 := by
  have h1 := integral_sqrt_part
  have h2 := integral_linear_part
  have hcont1 : Continuous (fun r : ℝ => r * Real.sqrt (r - 1)) := by fun_prop
  have hcont2 : Continuous (fun r : ℝ => r * (2 * r - 3)) := by fun_prop
  have hsplit : (fun r : ℝ => r * (Real.sqrt (r - 1) - (2 * r - 3)))
      = fun r : ℝ => r * Real.sqrt (r - 1) - r * (2 * r - 3) := by
    funext r; ring
  rw [hsplit]
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _)]
  rw [h1, h2]
  norm_num

private lemma g8_integrand_nonneg :
    ∀ r ∈ Icc (1 : ℝ) 2, 0 ≤ r * (Real.sqrt (r - 1) - (2 * r - 3)) := by
  intro r hr
  have hr1 : 1 ≤ r := hr.1
  have hle : 2 * r - 3 ≤ Real.sqrt (r - 1) := by
    rcases le_or_gt r (3 / 2) with hle | hgt
    · have : 2 * r - 3 ≤ 0 := by linarith
      linarith [Real.sqrt_nonneg (r - 1)]
    · have hnonneg : 0 ≤ 2 * r - 3 := by linarith
      have hsq : (2 * r - 3) ^ 2 ≤ r - 1 := by
        have hA : r - 2 ≤ 0 := by linarith [hr.2]
        have hB : 0 ≤ r - 5 / 4 := by linarith
        have hm := mul_nonpos_of_nonpos_of_nonneg hA hB
        nlinarith
      exact (Real.le_sqrt hnonneg (by linarith)).2 hsq
  have hpos : 0 ≤ r := by linarith
  exact mul_nonneg hpos (by linarith)

theorem p8 : p8_stmt := by
  unfold p8_stmt
  have hmeas : MeasurableSet (revolveXNeg1 region8) := revolveXNeg1_measurable
  have hreorder : Measurable reorderFun := by
    unfold reorderFun
    fun_prop
  have hSmeas : MeasurableSet (reorderFun ⁻¹' revolveXNeg1 region8) :=
    hmeas.preimage hreorder
  have hvol : volume (revolveXNeg1 region8)
      = volume (reorderFun ⁻¹' revolveXNeg1 region8) := by
    have hmp := reorder_measurePreserving
    exact (hmp.measure_preimage hmeas.nullMeasurableSet).symm
  rw [hvol, Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.prod_apply hSmeas]
  simp_rw [section8]
  have htrans : (fun p : ℝ × ℝ => g8 (Real.sqrt ((p.1 + 1) ^ 2 + p.2 ^ 2)))
      = fun p : ℝ × ℝ => f8 (p + (1, 0)) := by
    funext p
    simp [f8]
  rw [htrans, lintegral_add_right_eq_self f8 (1, 0)]
  rw [← lintegral_comp_polarCoord_symm f8]
  have hpoint : Set.EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f8 (polarCoord.symm p))
      (fun p : ℝ × ℝ => polarK8 p.1) polarCoord.target := by
    intro p hp
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hrad : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
      rw [hsq, Real.sqrt_sq (le_of_lt hrpos)]
    change ENNReal.ofReal p.1 • f8 (polarCoord.symm p) = polarK8 p.1
    rw [smul_eq_mul]
    unfold f8 g8 polarK8
    rw [hrad]
    by_cases hc : 1 ≤ p.1 ∧ p.1 ≤ 2
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact (ENNReal.ofReal_mul (le_of_lt hrpos)).symm
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [polarCoord_target]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setLIntegral_prod (f := fun p : ℝ × ℝ => polarK8 p.1)]
  · have hinner : ∀ r : ℝ, (∫⁻ θ in Ioo (-Real.pi) Real.pi, polarK8 r)
        = polarK8 r * ENNReal.ofReal (2 * Real.pi) := by
      intro r
      rw [setLIntegral_const]
      congr 1
      rw [Real.volume_Ioo]
      congr 1
      ring
    simp_rw [hinner]
    have hIoi : (∫⁻ r in Ioi (0 : ℝ), polarK8 r * ENNReal.ofReal (2 * Real.pi))
        = ∫⁻ r : ℝ, polarK8 r * ENNReal.ofReal (2 * Real.pi) := by
      rw [← lintegral_indicator measurableSet_Ioi
        (fun r : ℝ => polarK8 r * ENNReal.ofReal (2 * Real.pi))]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]
        have hz : polarK8 r = 0 := by
          have hrle : r ≤ 0 := not_lt.mp (by simpa [Set.mem_Ioi] using hr)
          have hnot : ¬ (1 ≤ r ∧ r ≤ 2) := by
            rintro ⟨h1, _⟩
            linarith
          simp [polarK8, hnot]
        simp [hz]
    rw [hIoi, lintegral_mul_const _ polarK8_measurable]
    have hKind : polarK8 = (Icc (1 : ℝ) 2).indicator
        (fun r : ℝ => ENNReal.ofReal (r * (Real.sqrt (r - 1) - (2 * r - 3)))) := by
      funext r
      by_cases hr : r ∈ Icc (1 : ℝ) 2
      · have h1 : 1 ≤ r := hr.1
        have h2 : r ≤ 2 := hr.2
        simp [polarK8, Set.indicator, hr, h1, h2]
      · have hnot : ¬ (1 ≤ r ∧ r ≤ 2) := by simpa [Set.mem_Icc] using hr
        simp [polarK8, Set.indicator, hr, hnot]
    rw [hKind, lintegral_indicator measurableSet_Icc]
    have hcont : Continuous (fun r : ℝ => r * (Real.sqrt (r - 1) - (2 * r - 3))) := by fun_prop
    rw [lintegral_Icc_ofReal (by norm_num : (1 : ℝ) ≤ 2) hcont g8_integrand_nonneg]
    rw [integral_g8]
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9 / 10)]
    congr 1
    ring
  · exact (polarK8_measurable.comp measurable_fst).aemeasurable

end

end awesome_exams.ma117.midterm.y2020_fall.p8
