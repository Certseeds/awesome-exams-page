module

public import awesome_exams.ma127.final.y2024_spring.p8.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p8

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hder : f' = g') :
    HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_deriv hder

private lemma divF8_eq (p : P3) : divF8 p = 2 := by
  unfold divF8
  rw [Fin.sum_univ_three]
  have h0 : partial8 (fun q : P3 => vecF8 q 0) 0 p = 1 := by
    unfold partial8
    have hfun : (fun t : ℝ => vecF8 (Function.update p 0 (p 0 + t)) 0) =
        fun t : ℝ => (p 0 + t) + Real.exp (p 1 * p 2) := by
      funext t
      simp [vecF8, Function.update]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 0)
    have hconst : HasDerivAt (fun _ : ℝ => Real.exp (p 1 * p 2)) 0 0 :=
      hasDerivAt_const 0 _
    have htot : HasDerivAt (fun t : ℝ => (p 0 + t) + Real.exp (p 1 * p 2)) 1 0 := by
      refine hasDerivAt_congr (hlin.add hconst) ?_ (by ring)
      intro t
      simp only [Pi.add_apply]
    exact htot.deriv
  have h1 : partial8 (fun q : P3 => vecF8 q 1) 1 p = 2 := by
    unfold partial8
    have hfun : (fun t : ℝ => vecF8 (Function.update p 1 (p 1 + t)) 1) =
        fun t : ℝ => 2 * (p 1 + t) - Real.log (1 + p 0 ^ 2) := by
      funext t
      simp [vecF8, Function.update]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => 2 * (p 1 + t)) 2 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).const_mul (2 : ℝ)
      simpa using h
    have hconst : HasDerivAt (fun _ : ℝ => Real.log (1 + p 0 ^ 2)) 0 0 :=
      hasDerivAt_const 0 _
    have htot : HasDerivAt
        (fun t : ℝ => 2 * (p 1 + t) - Real.log (1 + p 0 ^ 2)) 2 0 := by
      refine hasDerivAt_congr (hlin.sub hconst) ?_ (by ring)
      intro t
      simp only [Pi.sub_apply]
    exact htot.deriv
  have h2 : partial8 (fun q : P3 => vecF8 q 2) 2 p = -1 := by
    unfold partial8
    have hfun : (fun t : ℝ => vecF8 (Function.update p 2 (p 2 + t)) 2) =
        fun t : ℝ => -((p 2 + t) + (1 - p 0) / (1 + p 1 ^ 2)) := by
      funext t
      simp [vecF8, Function.update]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 2)
    have hconst : HasDerivAt (fun _ : ℝ => (1 - p 0) / (1 + p 1 ^ 2)) 0 0 :=
      hasDerivAt_const 0 _
    have hsum : HasDerivAt (fun t : ℝ => (p 2 + t) + (1 - p 0) / (1 + p 1 ^ 2)) 1 0 := by
      refine hasDerivAt_congr (hlin.add hconst) ?_ (by ring)
      intro t
      simp only [Pi.add_apply]
    have hneg : HasDerivAt
        (fun t : ℝ => -((p 2 + t) + (1 - p 0) / (1 + p 1 ^ 2))) (-1) 0 := by
      refine hasDerivAt_congr hsum.neg ?_ (by ring)
      intro t
      simp only [Pi.neg_apply]
    exact hneg.deriv
  rw [h0, h1, h2]
  norm_num

private lemma prodCongr_apply_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (p : α × γ) :
    (MeasurableEquiv.prodCongr ab cd) p = (ab p.1, cd p.2) := by rfl

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

private noncomputable def e3y : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1

private noncomputable def E3y : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  e3y.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)

private lemma e3y_apply (p : Fin 3 → ℝ) : e3y p = (p 1, Fin.removeNth 1 p) := by
  rw [e3y, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]

private lemma E3y_apply_1 (p : Fin 3 → ℝ) : (E3y p).1 = p 1 := by
  rw [E3y, MeasurableEquiv.trans_apply, e3y_apply, prodCongr_apply_eq]
  rfl

private lemma E3y_apply_2_1 (p : Fin 3 → ℝ) : (E3y p).2.1 = p 0 := by
  rw [E3y, MeasurableEquiv.trans_apply, e3y_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 1 p) 0 = p 0
  rw [Fin.removeNth_apply]
  have h0 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [h0]

private lemma E3y_apply_2_2 (p : Fin 3 → ℝ) : (E3y p).2.2 = p 2 := by
  rw [E3y, MeasurableEquiv.trans_apply, e3y_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 1 p) 1 = p 2
  rw [Fin.removeNth_apply]
  have h1 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  rw [h1]

private lemma E3y_mp : MeasurePreserving E3y (volume : Measure (Fin 3 → ℝ)) volume := by
  have h3 : MeasurePreserving e3y (volume : Measure (Fin 3 → ℝ))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have h2 : MeasurePreserving e2 (volume : Measure (Fin 2 → ℝ))
      (volume : Measure (ℝ × ℝ)) := volume_preserving_finTwoArrow ℝ
  have hid : MeasurePreserving (MeasurableEquiv.refl ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ) := MeasurePreserving.id (volume : Measure ℝ)
  have hp := hid.prod h2
  have hprod : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    convert hp using 1
    rfl
  have hcomp := hprod.comp h3
  convert hcomp using 1
  funext p
  rfl

private noncomputable def D8 : Set (ℝ × (ℝ × ℝ)) :=
  {q : ℝ × (ℝ × ℝ) |
    q.2.1 ^ 2 + 4 * q.2.2 ^ 2 ≤ q.1 ∧
      q.1 ≤ 36 - 3 * q.2.1 ^ 2 - 5 * q.2.2 ^ 2}

private lemma preimage_D8 : E3y ⁻¹' D8 = region8 := by
  ext p
  simp only [Set.mem_preimage, D8, region8, Set.mem_ofPred_eq]
  rw [E3y_apply_1 p, E3y_apply_2_1 p, E3y_apply_2_2 p]

private lemma D8_closed : IsClosed D8 := by
  have h1 : IsClosed {q : ℝ × (ℝ × ℝ) |
      q.2.1 ^ 2 + 4 * q.2.2 ^ 2 ≤ q.1} := by
    have hf : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 ^ 2 + 4 * q.2.2 ^ 2 := by fun_prop
    have hg : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := by fun_prop
    exact isClosed_le hf hg
  have h2 : IsClosed {q : ℝ × (ℝ × ℝ) |
      q.1 ≤ 36 - 3 * q.2.1 ^ 2 - 5 * q.2.2 ^ 2} := by
    have hf : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := by fun_prop
    have hg : Continuous fun q : ℝ × (ℝ × ℝ) =>
        36 - 3 * q.2.1 ^ 2 - 5 * q.2.2 ^ 2 := by fun_prop
    exact isClosed_le hf hg
  have hD : D8 = {q : ℝ × (ℝ × ℝ) |
      q.2.1 ^ 2 + 4 * q.2.2 ^ 2 ≤ q.1} ∩
      {q : ℝ × (ℝ × ℝ) | q.1 ≤ 36 - 3 * q.2.1 ^ 2 - 5 * q.2.2 ^ 2} := by
    ext q
    simp [D8]
  rw [hD]
  exact h1.inter h2

private lemma D8_measurable : MeasurableSet D8 := D8_closed.measurableSet

private noncomputable def box8 : Set (ℝ × (ℝ × ℝ)) :=
  Icc (0 : ℝ) 36 ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc (-2 : ℝ) 2)

private lemma box8_measurable : MeasurableSet box8 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma box8_compact : IsCompact box8 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma D8_subset_box : D8 ⊆ box8 := by
  intro q hq
  rcases hq with ⟨h1, h2⟩
  have hy0 : 0 ≤ q.1 := by
    have hsq : 0 ≤ q.2.1 ^ 2 + 4 * q.2.2 ^ 2 := by positivity
    linarith
  have hy36 : q.1 ≤ 36 := by
    have h3 : 0 ≤ 3 * q.2.1 ^ 2 + 5 * q.2.2 ^ 2 := by positivity
    linarith
  have hell : 4 * q.2.1 ^ 2 + 9 * q.2.2 ^ 2 ≤ 36 := by linarith
  have hx2 : q.2.1 ^ 2 ≤ 9 := by
    have hz : 0 ≤ 9 * q.2.2 ^ 2 := by positivity
    linarith
  have hz2 : q.2.2 ^ 2 ≤ 4 := by
    have hx : 0 ≤ 4 * q.2.1 ^ 2 := by positivity
    linarith
  have hxlo : -3 ≤ q.2.1 := by
    have hsq : 0 ≤ q.2.1 ^ 2 := sq_nonneg _
    nlinarith
  have hxhi : q.2.1 ≤ 3 := by
    have hsq : 0 ≤ q.2.1 ^ 2 := sq_nonneg _
    nlinarith
  have hzlo : -2 ≤ q.2.2 := by
    have hsq : 0 ≤ q.2.2 ^ 2 := sq_nonneg _
    nlinarith
  have hzhi : q.2.2 ≤ 2 := by
    have hsq : 0 ≤ q.2.2 ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨⟨hy0, hy36⟩, ⟨⟨hxlo, hxhi⟩, ⟨hzlo, hzhi⟩⟩⟩

private lemma integral_D8_const_one :
    (∫ _q in D8, (1 : ℝ)) =
      ∫ p : ℝ × ℝ,
        ∫ y : ℝ, D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (y, p) := by
  let F : ℝ × (ℝ × ℝ) → ℝ := D8.indicator (fun _ => (1 : ℝ))
  have hFmeas : Measurable F := measurable_const.indicator D8_measurable
  have hbound : ∀ q, ‖F q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D8
    · rw [show F q = 1 by simp [F, Set.indicator_of_mem hq], norm_one]
    · rw [show F q = 0 by simp [F, Set.indicator_of_notMem hq], norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box8) := by
    rw [isFiniteMeasure_restrict]
    exact box8_compact.measure_lt_top.ne
  have hIntB : Integrable F ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box8) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  have hEqFun : box8.indicator F = F := by
    funext q
    by_cases hq : q ∈ D8
    · have hb : q ∈ box8 := D8_subset_box hq
      simp [F, Set.indicator_of_mem hq, Set.indicator_of_mem hb]
    · simp [F, Set.indicator_of_notMem hq]
  have hIntBox : Integrable (box8.indicator F) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff box8_measurable).mpr hIntB
  have hIntGlobal : Integrable F (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable F ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntGlobal
  have hstep1 : (∫ q in D8, (1 : ℝ)) = ∫ q, F q :=
    (integral_indicator D8_measurable).symm
  rw [hstep1]
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod_symm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (f := F) hIntProd]

private lemma inner_y8 (p : ℝ × ℝ) :
    (∫ y : ℝ, D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (y, p)) =
      if 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 then
        36 - 4 * p.1 ^ 2 - 9 * p.2 ^ 2 else 0 := by
  let low := p.1 ^ 2 + 4 * p.2 ^ 2
  let high := 36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2
  have hslice : {y : ℝ | (y, p) ∈ D8} =
      if 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 then Icc low high else ∅ := by
    ext y
    by_cases hcond : 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36
    · have hif : (if 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 then Icc low high else ∅) =
          Icc low high := by simp [hcond]
      rw [hif]
      simp only [Set.mem_ofPred_eq, D8, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2⟩
    · have hif : (if 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 then Icc low high else ∅) =
          ∅ := by simp [hcond]
      rw [hif]
      simp only [Set.mem_ofPred_eq, D8, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have hle : low ≤ high := by linarith
      dsimp [low, high] at hle
      linarith
  have hfun : (fun y : ℝ => D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (y, p)) =
      ({y : ℝ | (y, p) ∈ D8}).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext y
    by_cases h : (y, p) ∈ D8 <;> simp [Set.indicator, h]
  rw [hfun, hslice]
  split_ifs with hcond
  · have hle : low ≤ high := by dsimp [low, high]; linarith
    rw [integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    rw [intervalIntegral.integral_const]
    simp
    dsimp [low, high]
    ring
  · simp

private noncomputable def Scale8 (q : ℝ × ℝ) : ℝ × ℝ :=
  (3 * q.1, 2 * q.2)

private noncomputable def DScale8 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![3, 0; 0, 2])

private lemma Scale8_eq_lin : Scale8 = ⇑DScale8 := by
  funext q
  apply Prod.ext
  · simp [Scale8, DScale8, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  · simp [Scale8, DScale8, Matrix.toLin_finTwoProd_toContinuousLinearMap]

private lemma hasFDerivAt_Scale8 (q : ℝ × ℝ) : HasFDerivAt Scale8 DScale8 q := by
  rw [Scale8_eq_lin]
  exact ContinuousLinearMap.hasFDerivAt DScale8

private lemma det_DScale8 : DScale8.det = 6 := by
  simp [DScale8, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]
  norm_num

private def Disk8 : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (1 : ℝ) ^ 2}

private lemma Disk8_measurable : MeasurableSet Disk8 := by
  have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma ellipse8_closed : IsClosed ellipse8 := by
  have hcont : Continuous fun p : ℝ × ℝ => 4 * p.1 ^ 2 + 9 * p.2 ^ 2 := by fun_prop
  exact isClosed_le hcont continuous_const

private lemma ellipse8_measurable : MeasurableSet ellipse8 :=
  ellipse8_closed.measurableSet

private lemma ellipse8_compact : IsCompact ellipse8 := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
    ellipse8_closed ?_
  intro p hp
  have hp' : 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 := by simpa [ellipse8] using hp
  have hx2 : p.1 ^ 2 ≤ 9 := by nlinarith [sq_nonneg p.2]
  have hz2 : p.2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg p.1]
  exact ⟨⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩,
    ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩⟩

private lemma Disk8_closed : IsClosed Disk8 := by
  have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact isClosed_le hcont continuous_const

private lemma Disk8_compact : IsCompact Disk8 := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    Disk8_closed ?_
  intro q hq
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := by simpa [Disk8] using hq
  exact ⟨⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2], by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩,
    ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2], by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩⟩

private lemma Scale8_image : Scale8 '' Disk8 = ellipse8 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hcalc : 4 * (3 * q.1) ^ 2 + 9 * (2 * q.2) ^ 2 = 36 * (q.1 ^ 2 + q.2 ^ 2) := by ring
    have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ (1 : ℝ) := by simpa [Disk8] using hq
    simp only [ellipse8, Set.mem_ofPred_eq]
    dsimp [Scale8]
    rw [hcalc]
    nlinarith [hq']
  · intro hp
    refine ⟨(p.1 / 3, p.2 / 2), ?_, ?_⟩
    · have hcalc : (p.1 / 3) ^ 2 + (p.2 / 2) ^ 2 =
          (4 * p.1 ^ 2 + 9 * p.2 ^ 2) / 36 := by
        field_simp
        ring
      have hp' : 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 := by simpa [ellipse8] using hp
      simp only [Disk8, Set.mem_ofPred_eq, one_pow]
      rw [hcalc]
      exact (div_le_one (by norm_num : (0 : ℝ) < 36)).mpr hp'
    · dsimp [Scale8]
      ext <;> field_simp

private lemma Scale8_injOn : Set.InjOn Scale8 Disk8 := by
  intro q hq q' hq' h
  simp only [Scale8, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2⟩
  ext
  · linarith
  · linarith

private lemma theta_one8 :
    (∫ _θ : ℝ, (1 : ℝ) ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 2 * Real.pi := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

private lemma disk_integral_one_minus_sq :
    (∫ q in Disk8, (1 - q.1 ^ 2 - q.2 ^ 2)) = Real.pi / 2 := by
  let g : ℝ × ℝ → ℝ := fun q => 1 - q.1 ^ 2 - q.2 ^ 2
  have hSmeas : MeasurableSet Disk8 := Disk8_measurable
  have hstep1 : (∫ q in Disk8, g q) = ∫ q : ℝ × ℝ, Disk8.indicator g q :=
    (integral_indicator hSmeas).symm
  change (∫ q in Disk8, g q) = Real.pi / 2
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, Disk8.indicator g q) =
      ∫ p in polarCoord.target, p.1 • Disk8.indicator g (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (Disk8.indicator g)).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • Disk8.indicator g (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ 1 then p.1 * (1 - p.1 ^ 2) else 0) * 1)
      polarCoord.target := by
    intro p hp
    change p.1 • Disk8.indicator g (polarCoord.symm p) =
      (if p.1 ≤ 1 then p.1 * (1 - p.1 ^ 2) else 0) * 1
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hgval : g (polarCoord.symm p) = 1 - p.1 ^ 2 := by
      dsimp [g]
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ Disk8 ↔ p.1 ≤ 1 := by
      dsimp [Disk8]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - 1), hrpos, h]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le]
    by_cases hle : p.1 ≤ 1
    · have hmem : polarCoord.symm p ∈ Disk8 := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem, hgval]
      simp [hle]
    · have hnot : polarCoord.symm p ∉ Disk8 := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then p.1 * (1 - p.1 ^ 2) else 0) * 1) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r * (1 - r ^ 2) else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ 1 then r * (1 - r ^ 2) else 0))
      (fun _ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r * (1 - r ^ 2) else 0)) = 1 / 4 := by
    have hind : (fun r : ℝ => if r ≤ 1 then r * (1 - r ^ 2) else 0) =
        (Iic 1).indicator (fun r : ℝ => r - r ^ 3) := by
      funext r
      by_cases h : r ≤ 1
      · simp [Set.indicator, h, mul_sub, mul_one]
        ring
      · simp [Set.indicator, h]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc (0 : ℝ) 1 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change (∫ r in (0 : ℝ)..1, r - r ^ 3) = 1 / 4
    have h1 : IntervalIntegrable (fun r : ℝ => r) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ => r).intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ => r ^ 3).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (f := fun r : ℝ => r)
      (g := fun r : ℝ => r ^ 3) h1 h3]
    rw [integral_id, integral_pow]
    norm_num
  have htheta_int : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := theta_one8
  rw [hr_int, htheta_int]
  ring

private lemma volume8_eq : (∫ _p in region8, (1 : ℝ)) = 108 * Real.pi := by
  have hstep1 : (∫ p in region8, (1 : ℝ)) = ∫ q in D8, (1 : ℝ) := by
    have h := (E3y_mp).setIntegral_preimage_emb E3y.measurableEmbedding
      (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) D8
    rw [preimage_D8] at h
    exact h
  rw [hstep1, integral_D8_const_one]
  simp_rw [inner_y8]
  have hE : (fun p : ℝ × ℝ =>
      if 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 then
        36 - 4 * p.1 ^ 2 - 9 * p.2 ^ 2 else 0) =
      ellipse8.indicator (fun p : ℝ × ℝ => 36 - 4 * p.1 ^ 2 - 9 * p.2 ^ 2) := by
    funext p
    by_cases hp : p ∈ ellipse8
    · have hcond : 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 := by simpa [ellipse8] using hp
      rw [Set.indicator_of_mem hp]
      simp [hcond]
    · have hcond : ¬ 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36 := by
        intro h
        apply hp
        simpa [ellipse8] using h
      rw [Set.indicator_of_notMem hp]
      simp [hcond]
  rw [hE, integral_indicator ellipse8_measurable]
  have hderiv : ∀ q ∈ Disk8, HasFDerivWithinAt Scale8 DScale8 Disk8 q := by
    intro q _
    exact (hasFDerivAt_Scale8 q).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := Disk8)
    (f := Scale8) (f' := fun _ => DScale8) Disk8_measurable hderiv Scale8_injOn
    (fun p : ℝ × ℝ => 36 - 4 * p.1 ^ 2 - 9 * p.2 ^ 2)
  rw [Scale8_image] at hJ
  rw [hJ]
  have hsimp : (∫ q in Disk8, |DScale8.det| •
        (36 - 4 * (Scale8 q).1 ^ 2 - 9 * (Scale8 q).2 ^ 2)) =
      ∫ q in Disk8, (216 : ℝ) * (1 - q.1 ^ 2 - q.2 ^ 2) := by
    apply setIntegral_congr_fun Disk8_measurable
    intro q hq
    rw [det_DScale8]
    simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), smul_eq_mul]
    dsimp [Scale8]
    ring
  rw [hsimp]
  rw [MeasureTheory.integral_const_mul, disk_integral_one_minus_sq]
  ring

private lemma normalS1_8_eq (x z : ℝ) :
    normalS1_8 x z = ![2 * x, -1, 8 * z] := by
  have hx0 : deriv (fun t : ℝ => surfS1_8 t z 0) x = 1 := by
    simp [surfS1_8]
  have hx1 : deriv (fun t : ℝ => surfS1_8 t z 1) x = 2 * x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h := hpow.add_const (4 * z ^ 2)
    have heq : (fun t : ℝ => surfS1_8 t z 1) = fun t : ℝ => t ^ 2 + 4 * z ^ 2 := by
      funext t; simp [surfS1_8]
    rw [heq]
    exact h.deriv
  have hx2 : deriv (fun t : ℝ => surfS1_8 t z 2) x = 0 := by
    simp [surfS1_8]
  have hz0 : deriv (fun t : ℝ => surfS1_8 x t 0) z = 0 := by
    simp [surfS1_8]
  have hz1 : deriv (fun t : ℝ => surfS1_8 x t 1) z = 8 * z := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    have h := (hpow.const_mul 4).const_add (x ^ 2)
    have hd : deriv (fun t : ℝ => x ^ 2 + 4 * t ^ 2) z = 4 * (2 * z) := h.deriv
    have heq : (fun t : ℝ => surfS1_8 x t 1) = fun t : ℝ => x ^ 2 + 4 * t ^ 2 := by
      funext t; simp [surfS1_8]
    rw [heq, hd]
    ring
  have hz2 : deriv (fun t : ℝ => surfS1_8 x t 2) z = 1 := by
    simp [surfS1_8]
  funext i
  fin_cases i <;>
    simp [normalS1_8, cross3, hx0, hx1, hx2, hz0, hz1, hz2]

private lemma normalS2_8_eq (x z : ℝ) :
    normalS2_8 x z = ![6 * x, 1, 10 * z] := by
  have hx0 : deriv (fun t : ℝ => surfS2_8 t z 0) x = 1 := by
    simp [surfS2_8]
  have hx1 : deriv (fun t : ℝ => surfS2_8 t z 1) x = -6 * x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h := ((hasDerivAt_const x (36 : ℝ)).sub (hpow.const_mul 3)).sub_const (5 * z ^ 2)
    have hd : deriv (fun t : ℝ => 36 - 3 * t ^ 2 - 5 * z ^ 2) x = 0 - 3 * (2 * x) := h.deriv
    have heq : (fun t : ℝ => surfS2_8 t z 1) = fun t : ℝ => 36 - 3 * t ^ 2 - 5 * z ^ 2 := by
      funext t; simp [surfS2_8]
    rw [heq, hd]
    ring
  have hx2 : deriv (fun t : ℝ => surfS2_8 t z 2) x = 0 := by
    simp [surfS2_8]
  have hz0 : deriv (fun t : ℝ => surfS2_8 x t 0) z = 0 := by
    simp [surfS2_8]
  have hz1 : deriv (fun t : ℝ => surfS2_8 x t 1) z = -10 * z := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    have h := (hasDerivAt_const z (36 - 3 * x ^ 2)).sub (hpow.const_mul 5)
    have hd : deriv (fun t : ℝ => 36 - 3 * x ^ 2 - 5 * t ^ 2) z = 0 - 5 * (2 * z) := h.deriv
    have heq : (fun t : ℝ => surfS2_8 x t 1) = fun t : ℝ => 36 - 3 * x ^ 2 - 5 * t ^ 2 := by
      funext t; simp [surfS2_8]
    rw [heq, hd]
    ring
  have hz2 : deriv (fun t : ℝ => surfS2_8 x t 2) z = 1 := by
    simp [surfS2_8]
  funext i
  fin_cases i <;>
    simp [normalS2_8, cross3, hx0, hx1, hx2, hz0, hz1, hz2]

private lemma integrandS1_eq (p : ℝ × ℝ) :
    dot3 (vecF8 (surfS1_8 p.1 p.2)) (normalS1_8 p.1 p.2) =
      -16 * p.2 ^ 2 + Real.log (1 + p.1 ^ 2) +
        2 * p.1 * Real.exp ((p.1 ^ 2 + 4 * p.2 ^ 2) * p.2) -
        8 * p.2 * (1 - p.1) / (1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2) := by
  rw [normalS1_8_eq]
  simp only [dot3, vecF8, surfS1_8, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma integrandS2_eq (p : ℝ × ℝ) :
    dot3 (vecF8 (surfS2_8 p.1 p.2)) (normalS2_8 p.1 p.2) =
      72 - 20 * p.2 ^ 2 - Real.log (1 + p.1 ^ 2) +
        6 * p.1 * Real.exp ((36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) * p.2) -
        10 * p.2 * (1 - p.1) / (1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2) := by
  rw [normalS2_8_eq]
  simp only [dot3, vecF8, surfS2_8, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma continuous_integrableOn_compact {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hs : IsCompact s) (hf : Continuous f) :
    IntegrableOn f s volume := by
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict s) := by
    rw [isFiniteMeasure_restrict]
    exact hs.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with p hp
  exact hC p hp

private noncomputable def DFlipX8 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![-1, 0; 0, 1])

private noncomputable def DFlipZ8 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![1, 0; 0, -1])

private lemma DFlipX8_apply (p : ℝ × ℝ) : DFlipX8 p = (-p.1, p.2) := by
  apply Prod.ext
  · simp [DFlipX8, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  · simp [DFlipX8, Matrix.toLin_finTwoProd_toContinuousLinearMap]

private lemma DFlipZ8_apply (p : ℝ × ℝ) : DFlipZ8 p = (p.1, -p.2) := by
  apply Prod.ext
  · simp [DFlipZ8, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  · simp [DFlipZ8, Matrix.toLin_finTwoProd_toContinuousLinearMap]

private lemma det_DFlipX8 : DFlipX8.det = -1 := by
  simp [DFlipX8, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]

private lemma det_DFlipZ8 : DFlipZ8.det = -1 := by
  simp [DFlipZ8, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]

private lemma setIntegral_eq_zero_of_odd_flipX {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, f (-p.1, p.2) = -f p) :
    (∫ p in ellipse8, f p) = 0 := by
  have himg : DFlipX8 '' ellipse8 = ellipse8 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [DFlipX8_apply]
      simpa [ellipse8] using hq
    · intro hp
      refine ⟨(-p.1, p.2), ?_, ?_⟩
      · simpa [ellipse8] using hp
      · rw [DFlipX8_apply]; ext <;> simp
  have hinj : Set.InjOn DFlipX8 ellipse8 := by
    intro p _ q _ h
    rw [DFlipX8_apply, DFlipX8_apply, Prod.mk.injEq] at h
    ext <;> linarith
  have hderiv : ∀ p ∈ ellipse8, HasFDerivWithinAt DFlipX8 DFlipX8 ellipse8 p :=
    fun p _ => (ContinuousLinearMap.hasFDerivAt DFlipX8).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := ellipse8)
    (f := DFlipX8) (f' := fun _ => DFlipX8) ellipse8_measurable hderiv hinj f
  rw [himg] at hJ
  have hneg : (∫ p in ellipse8, |DFlipX8.det| • f (DFlipX8 p)) = -(∫ p in ellipse8, f p) := by
    have hcongr : (∫ p in ellipse8, |DFlipX8.det| • f (DFlipX8 p)) =
        ∫ p in ellipse8, -f p := by
      apply setIntegral_congr_fun ellipse8_measurable
      intro p _
      dsimp only
      rw [det_DFlipX8, DFlipX8_apply, hf]
      norm_num
    rw [hcongr, integral_neg]
  linarith

private lemma setIntegral_eq_zero_of_odd_flipZ {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, f (p.1, -p.2) = -f p) :
    (∫ p in ellipse8, f p) = 0 := by
  have himg : DFlipZ8 '' ellipse8 = ellipse8 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [DFlipZ8_apply]
      simpa [ellipse8] using hq
    · intro hp
      refine ⟨(p.1, -p.2), ?_, ?_⟩
      · simpa [ellipse8] using hp
      · rw [DFlipZ8_apply]; ext <;> simp
  have hinj : Set.InjOn DFlipZ8 ellipse8 := by
    intro p _ q _ h
    rw [DFlipZ8_apply, DFlipZ8_apply, Prod.mk.injEq] at h
    ext <;> linarith
  have hderiv : ∀ p ∈ ellipse8, HasFDerivWithinAt DFlipZ8 DFlipZ8 ellipse8 p :=
    fun p _ => (ContinuousLinearMap.hasFDerivAt DFlipZ8).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := ellipse8)
    (f := DFlipZ8) (f' := fun _ => DFlipZ8) ellipse8_measurable hderiv hinj f
  rw [himg] at hJ
  have hneg : (∫ p in ellipse8, |DFlipZ8.det| • f (DFlipZ8 p)) = -(∫ p in ellipse8, f p) := by
    have hcongr : (∫ p in ellipse8, |DFlipZ8.det| • f (DFlipZ8 p)) =
        ∫ p in ellipse8, -f p := by
      apply setIntegral_congr_fun ellipse8_measurable
      intro p _
      dsimp only
      rw [det_DFlipZ8, DFlipZ8_apply, hf]
      norm_num
    rw [hcongr, integral_neg]
  linarith

private lemma disk_integral_one_minus_two_sq :
    (∫ q in Disk8, (1 - 2 * q.2 ^ 2)) = Real.pi / 2 := by
  have hswap_mp : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap
  have hswap_pre : (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) ⁻¹' Disk8 = Disk8 := by
    ext q
    change q.2 ^ 2 + q.1 ^ 2 ≤ (1 : ℝ) ^ 2 ↔ q.1 ^ 2 + q.2 ^ 2 ≤ (1 : ℝ) ^ 2
    constructor <;> intro h <;> linarith
  have hsq_eq : (∫ q in Disk8, q.2 ^ 2) = ∫ q in Disk8, q.1 ^ 2 := by
    have h := hswap_mp.setIntegral_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (fun q : ℝ × ℝ => q.1 ^ 2) Disk8
    rw [hswap_pre] at h
    exact h
  have hI1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) Disk8 volume :=
    continuous_integrableOn_compact Disk8_compact continuous_const
  have hIx : IntegrableOn (fun q : ℝ × ℝ => q.1 ^ 2) Disk8 volume :=
    continuous_integrableOn_compact Disk8_compact (by fun_prop)
  have hIy : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ 2) Disk8 volume :=
    continuous_integrableOn_compact Disk8_compact (by fun_prop)
  have hI1x : IntegrableOn (fun q : ℝ × ℝ => (1 : ℝ) - q.1 ^ 2) Disk8 volume :=
    continuous_integrableOn_compact Disk8_compact (by fun_prop)
  have h1 : (∫ q in Disk8, (1 - 2 * q.2 ^ 2)) =
      (∫ _q in Disk8, (1 : ℝ)) - 2 * (∫ q in Disk8, q.2 ^ 2) := by
    rw [integral_sub hI1 (hIy.const_mul 2), integral_const_mul]
  have h2 : (∫ q in Disk8, (1 - q.1 ^ 2 - q.2 ^ 2)) =
      (∫ _q in Disk8, (1 : ℝ)) - (∫ q in Disk8, q.1 ^ 2) - (∫ q in Disk8, q.2 ^ 2) := by
    rw [integral_sub hI1x hIy, integral_sub hI1 hIx]
  rw [← disk_integral_one_minus_sq, h1, h2, hsq_eq]
  ring

private lemma boundaryFlux8_eq : boundaryFlux8 = 216 * Real.pi := by
  unfold boundaryFlux8
  let f1 : ℝ × ℝ → ℝ := fun p => dot3 (vecF8 (surfS1_8 p.1 p.2)) (normalS1_8 p.1 p.2)
  let f2 : ℝ × ℝ → ℝ := fun p => dot3 (vecF8 (surfS2_8 p.1 p.2)) (normalS2_8 p.1 p.2)
  let poly : ℝ × ℝ → ℝ := fun p => 72 - 36 * p.2 ^ 2
  let oddX : ℝ × ℝ → ℝ := fun p =>
    2 * p.1 * Real.exp ((p.1 ^ 2 + 4 * p.2 ^ 2) * p.2) +
      6 * p.1 * Real.exp ((36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) * p.2)
  let oddZ : ℝ × ℝ → ℝ := fun p =>
    -(8 * p.2 * (1 - p.1) / (1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2)) -
      10 * p.2 * (1 - p.1) / (1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2)
  have hden0 : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 ≠ 0 := fun p => by positivity
  have hden1 : ∀ p : ℝ × ℝ, 1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2 ≠ 0 := fun p => by positivity
  have hden2 : ∀ p : ℝ × ℝ, 1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2 ≠ 0 := fun p => by positivity
  have hf1_cont : Continuous f1 := by
    have heq : f1 = fun p : ℝ × ℝ =>
        -16 * p.2 ^ 2 + Real.log (1 + p.1 ^ 2) +
          2 * p.1 * Real.exp ((p.1 ^ 2 + 4 * p.2 ^ 2) * p.2) -
          8 * p.2 * (1 - p.1) / (1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2) := by
      funext p; exact integrandS1_eq p
    rw [heq]
    have hlog : Continuous fun p : ℝ × ℝ => Real.log (1 + p.1 ^ 2) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + p.1 ^ 2).log hden0
    have hfrac : Continuous fun p : ℝ × ℝ =>
        8 * p.2 * (1 - p.1) / (1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) hden1
    have hrest : Continuous fun p : ℝ × ℝ =>
        -16 * p.2 ^ 2 + 2 * p.1 * Real.exp ((p.1 ^ 2 + 4 * p.2 ^ 2) * p.2) := by
      fun_prop
    have htot := (hrest.add hlog).sub hfrac
    convert htot using 1
    funext p
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hf2_cont : Continuous f2 := by
    have heq : f2 = fun p : ℝ × ℝ =>
        72 - 20 * p.2 ^ 2 - Real.log (1 + p.1 ^ 2) +
          6 * p.1 * Real.exp ((36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) * p.2) -
          10 * p.2 * (1 - p.1) / (1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2) := by
      funext p; exact integrandS2_eq p
    rw [heq]
    have hlog : Continuous fun p : ℝ × ℝ => Real.log (1 + p.1 ^ 2) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + p.1 ^ 2).log hden0
    have hfrac : Continuous fun p : ℝ × ℝ =>
        10 * p.2 * (1 - p.1) / (1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) hden2
    have hrest : Continuous fun p : ℝ × ℝ =>
        72 - 20 * p.2 ^ 2 + 6 * p.1 * Real.exp ((36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) * p.2) := by
      fun_prop
    have htot := (hrest.sub hlog).sub hfrac
    convert htot using 1
    funext p
    simp only [Pi.sub_apply]
    ring
  have hpoly_cont : Continuous poly := by dsimp [poly]; fun_prop
  have hoddX_cont : Continuous oddX := by dsimp [oddX]; fun_prop
  have hoddZ_cont : Continuous oddZ := by
    dsimp [oddZ]
    have h1 : Continuous fun p : ℝ × ℝ =>
        8 * p.2 * (1 - p.1) / (1 + (p.1 ^ 2 + 4 * p.2 ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) hden1
    have h2 : Continuous fun p : ℝ × ℝ =>
        10 * p.2 * (1 - p.1) / (1 + (36 - 3 * p.1 ^ 2 - 5 * p.2 ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) hden2
    exact h1.neg.sub h2
  have hsum_int : (∫ p in ellipse8, f1 p) + (∫ p in ellipse8, f2 p) =
      ∫ p in ellipse8, (f1 p + f2 p) :=
    (integral_add (continuous_integrableOn_compact ellipse8_compact hf1_cont)
      (continuous_integrableOn_compact ellipse8_compact hf2_cont)).symm
  have hdecomp : (fun p : ℝ × ℝ => f1 p + f2 p) = fun p => (poly p + oddX p) + oddZ p := by
    funext p
    dsimp [f1, f2, poly, oddX, oddZ]
    rw [integrandS1_eq p, integrandS2_eq p]
    ring
  change (∫ p in ellipse8, f1 p) + (∫ p in ellipse8, f2 p) = 216 * Real.pi
  rw [hsum_int, hdecomp]
  have hpoly_oddX_int : IntegrableOn (fun p : ℝ × ℝ => poly p + oddX p) ellipse8 volume :=
    continuous_integrableOn_compact ellipse8_compact (hpoly_cont.add hoddX_cont)
  rw [integral_add hpoly_oddX_int
    (continuous_integrableOn_compact ellipse8_compact hoddZ_cont)]
  rw [integral_add
    (continuous_integrableOn_compact ellipse8_compact hpoly_cont)
    (continuous_integrableOn_compact ellipse8_compact hoddX_cont)]
  have hoddX_zero : (∫ p in ellipse8, oddX p) = 0 := by
    refine setIntegral_eq_zero_of_odd_flipX ?_
    intro p
    dsimp [oddX]
    simp only [neg_sq]
    ring
  have hoddZ_zero : (∫ p in ellipse8, oddZ p) = 0 := by
    refine setIntegral_eq_zero_of_odd_flipZ ?_
    intro p
    dsimp [oddZ]
    simp only [neg_sq]
    ring
  rw [hoddX_zero, hoddZ_zero, add_zero, add_zero]
  have hderiv : ∀ q ∈ Disk8, HasFDerivWithinAt Scale8 DScale8 Disk8 q := by
    intro q _
    exact (hasFDerivAt_Scale8 q).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := Disk8)
    (f := Scale8) (f' := fun _ => DScale8) Disk8_measurable hderiv Scale8_injOn poly
  rw [Scale8_image] at hJ
  rw [hJ]
  have hsimp : (∫ q in Disk8, |DScale8.det| • poly (Scale8 q)) =
      ∫ q in Disk8, (432 : ℝ) * (1 - 2 * q.2 ^ 2) := by
    apply setIntegral_congr_fun Disk8_measurable
    intro q _
    rw [det_DScale8]
    simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), smul_eq_mul, poly, Scale8]
    ring
  rw [hsimp, MeasureTheory.integral_const_mul, disk_integral_one_minus_two_sq]
  ring

theorem p8 : p8_stmt := by
  refine ⟨boundaryFlux8_eq, ?_⟩
  have hdiv : (fun p : P3 => divF8 p) = fun _ : P3 => (2 : ℝ) := by
    funext p
    exact divF8_eq p
  rw [hdiv]
  have hconst : (∫ _p in region8, (2 : ℝ)) = 2 * (∫ _p in region8, (1 : ℝ)) := by
    have hfun : (fun _ : P3 => (2 : ℝ)) = fun _ : P3 => 2 * (1 : ℝ) := by
      funext p
      norm_num
    rw [hfun]
    rw [MeasureTheory.integral_const_mul]
  rw [hconst, volume8_eq]
  ring

end

end awesome_exams.ma127.final.y2024_spring.p8
