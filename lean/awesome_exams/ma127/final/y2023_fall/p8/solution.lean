module

public import awesome_exams.ma127.final.y2023_fall.p8.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Set

namespace awesome_exams.ma127.final.y2023_fall.p8

public section

private lemma prodCongr_apply_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (p : α × γ) :
    (MeasurableEquiv.prodCongr ab cd) p = (ab p.1, cd p.2) := by rfl

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

private noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

private noncomputable def E3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  e3.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)

private lemma e3_apply (p : Fin 3 → ℝ) : e3 p = (p 2, Fin.removeNth 2 p) := by
  rw [e3, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]

private lemma E3_apply_1 (p : Fin 3 → ℝ) : (E3 p).1 = p 2 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  rfl

private lemma E3_apply_2_1 (p : Fin 3 → ℝ) : (E3 p).2.1 = p 0 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 2 p) 0 = p 0
  rw [Fin.removeNth_apply]
  have h0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [h0]

private lemma E3_apply_2_2 (p : Fin 3 → ℝ) : (E3 p).2.2 = p 1 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 2 p) 1 = p 1
  rw [Fin.removeNth_apply]
  have h1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  rw [h1]

private lemma E3_mp : MeasurePreserving E3 (volume : Measure (Fin 3 → ℝ)) volume := by
  have h3 : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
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
  rfl

private lemma disk_measurable (R : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
  have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma disk_area (R : ℝ) (hR : 0 ≤ R) :
    (∫ _ in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}, (1 : ℝ)) = Real.pi * R ^ 2 := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  have hSmeas : MeasurableSet S := disk_measurable R
  have hstep1 : (∫ q in S, (1 : ℝ)) = ∫ q : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, (1 : ℝ)) = Real.pi * R ^ 2
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) q) =
      ∫ p in polarCoord.target, p.1 • S.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator (fun _ => (1 : ℝ)))).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ R then p.1 else 0) * 1)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (polarCoord.symm p) =
      (if p.1 ≤ R then p.1 else 0) * 1
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ R := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - R), hrpos, h, hR]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le, hR]
    by_cases hle : p.1 ≤ R
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem]
      simp [hle]
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ R then p.1 else 0) * 1) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ R then r else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ R then r else 0)) (fun _ : ℝ => (1 : ℝ))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ R then r else 0)) = R ^ 2 / 2 := by
    have hind : (fun r : ℝ => if r ≤ R then r else 0) = (Iic R).indicator (id : ℝ → ℝ) := by
      funext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic R = Ioc (0 : ℝ) R := by
      ext r; simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le hR]
    change (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2
    rw [integral_id]
    ring
  have htheta_int : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    rw [max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [hr_int, htheta_int]
  ring


private noncomputable def D8 : Set (ℝ × (ℝ × ℝ)) :=
  {q : ℝ × (ℝ × ℝ) |
    q.2.1 ^ 2 + q.2.2 ^ 2 + 4 * q.1 ^ 2 ≤ 9 ∧
      Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ q.1}

private lemma preimage_D8 : E3 ⁻¹' D8 = solid8 := by
  ext p
  simp only [Set.mem_preimage, D8, solid8, Set.mem_ofPred_eq]
  rw [E3_apply_1 p, E3_apply_2_1 p, E3_apply_2_2 p]

private lemma D8_measurable : MeasurableSet D8 := by
  have h1 : Continuous fun q : ℝ × (ℝ × ℝ) =>
      q.2.1 ^ 2 + q.2.2 ^ 2 + 4 * q.1 ^ 2 := by fun_prop
  have h2 : Continuous fun q : ℝ × (ℝ × ℝ) =>
      Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
  exact (measurableSet_le h1.measurable measurable_const).inter
    (measurableSet_le h2.measurable continuous_fst.measurable)

private lemma volume8_eq_D8 : volume8 = ∫ _ in D8, (1 : ℝ) := by
  unfold volume8
  have hmeas : MeasurableSet solid8 := by
    rw [← preimage_D8]
    exact D8_measurable.preimage E3.measurable
  have h := E3_mp.setIntegral_preimage_emb E3.measurableEmbedding
      (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) D8
  rw [preimage_D8] at h
  exact h

private noncomputable def box8 : Set (ℝ × (ℝ × ℝ)) :=
  Set.Icc (0 : ℝ) (3 / 2) ×ˢ
    (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3)

private lemma box8_compact : IsCompact box8 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma box8_measurable : MeasurableSet box8 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma D8_subset_box : D8 ⊆ box8 := by
  intro q hq
  rcases hq with ⟨h1, h2⟩
  have hx2 : 0 ≤ q.2.1 ^ 2 := sq_nonneg q.2.1
  have hy2 : 0 ≤ q.2.2 ^ 2 := sq_nonneg q.2.2
  have hz2 : 0 ≤ q.1 ^ 2 := sq_nonneg q.1
  have hz0 : 0 ≤ q.1 := le_trans (Real.sqrt_nonneg _) h2
  have h4z2 : 4 * q.1 ^ 2 ≤ 9 := by linarith
  have h2zsq : (2 * q.1) ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith
  have h2zabs : |2 * q.1| ≤ 3 := abs_le_of_sq_le_sq h2zsq (by norm_num)
  have hzle : q.1 ≤ 3 / 2 := by
    have := (abs_le.mp h2zabs).2
    linarith
  have hx2le : q.2.1 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith
  have hy2le : q.2.2 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith
  have hxabs : |q.2.1| ≤ 3 := abs_le_of_sq_le_sq hx2le (by norm_num)
  have hyabs : |q.2.2| ≤ 3 := abs_le_of_sq_le_sq hy2le (by norm_num)
  exact ⟨⟨hz0, hzle⟩, ⟨abs_le.mp hxabs, abs_le.mp hyabs⟩⟩

private lemma integral_D8_eq_iterated :
    (∫ _ in D8, (1 : ℝ)) =
      ∫ z : ℝ, (∫ xy : ℝ × ℝ,
        D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (z, xy)) := by
  have hDmeas := D8_measurable
  rw [← integral_indicator hDmeas]
  have hmeasInd : Measurable
      (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))) :=
    measurable_const.indicator hDmeas
  have hboundInd : ∀ q, ‖D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D8
    · rw [Set.indicator_of_mem hq]
      simp
    · rw [Set.indicator_of_notMem hq, norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box8) := by
    rw [isFiniteMeasure_restrict]
    exact box8_compact.measure_lt_top.ne
  have hIntB : Integrable (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)))
      ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box8) :=
    Integrable.of_bound hmeasInd.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hboundInd)
  have hEqFun : box8.indicator (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))) =
      D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) := by
    funext q
    by_cases hq : q ∈ D8
    · rw [Set.indicator_of_mem (D8_subset_box hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hb : q ∈ box8
      · rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hq]
      · rw [Set.indicator_of_notMem hb]
  have hIntBox : Integrable (box8.indicator
      (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))))
      (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff box8_measurable).mpr hIntB
  have hIntGlobal : Integrable (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)))
      (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable (D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntGlobal
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))
    (f := D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))) hIntProd]

private lemma M8_nonneg (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (3 / 2)) :
    0 ≤ min (9 - 4 * z ^ 2) (z ^ 2) := by
  apply le_min
  · have hz2le : z ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
    have hconst : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
    rw [hconst] at hz2le
    linarith
  · positivity

private lemma slice8_eq_disk (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (3 / 2)) :
    {xy : ℝ × ℝ | (z, xy) ∈ D8} =
      {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤
        (Real.sqrt (min (9 - 4 * z ^ 2) (z ^ 2))) ^ 2} := by
  ext xy
  simp only [Set.mem_ofPred_eq, D8]
  rw [Real.sq_sqrt (M8_nonneg z hz)]
  constructor
  · rintro ⟨h1, h2⟩
    have hsqrt := (Real.sqrt_le_iff.mp h2).2
    exact le_min (by linarith) hsqrt
  · intro hmin
    constructor
    · have hle1 := le_trans hmin (min_le_left _ _)
      linarith
    · rw [Real.sqrt_le_iff]
      exact ⟨hz.1, le_trans hmin (min_le_right _ _)⟩

private lemma inner8_eq (z : ℝ) :
    (∫ xy : ℝ × ℝ,
        D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (z, xy)) =
      if z ∈ Set.Icc (0 : ℝ) (3 / 2) then
        Real.pi * min (9 - 4 * z ^ 2) (z ^ 2) else 0 := by
  by_cases hz : z ∈ Set.Icc (0 : ℝ) (3 / 2)
  · rw [ite_eq_left hz]
    let R : ℝ := Real.sqrt (min (9 - 4 * z ^ 2) (z ^ 2))
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = min (9 - 4 * z ^ 2) (z ^ 2) :=
      Real.sq_sqrt (M8_nonneg z hz)
    have hslice : {xy : ℝ × ℝ | (z, xy) ∈ D8} =
        {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ R ^ 2} := slice8_eq_disk z hz
    have hfun : (fun xy : ℝ × ℝ =>
        D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (z, xy)) =
        ({xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ R ^ 2}).indicator
          (fun _ : ℝ × ℝ => (1 : ℝ)) := by
      funext xy
      by_cases h : (z, xy) ∈ D8
      · have h' : xy ∈ {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ R ^ 2} := by
          rw [← hslice]
          exact h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      · have h' : xy ∉ {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ R ^ 2} := by
          intro hmem
          rw [← hslice] at hmem
          exact h hmem
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [hfun, integral_indicator (disk_measurable R), disk_area R hR, hR2]
  · rw [ite_eq_right hz]
    have hzero : (fun xy : ℝ × ℝ =>
        D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (z, xy)) =
        fun _ : ℝ × ℝ => 0 := by
      funext xy
      have hnot : (z, xy) ∉ D8 := by
        intro h
        apply hz
        have hz0 : 0 ≤ z := le_trans (Real.sqrt_nonneg _) h.2
        have hxy_nonneg : 0 ≤ xy.1 ^ 2 + xy.2 ^ 2 := by positivity
        have h4z2 : 4 * z ^ 2 ≤ 9 := by linarith [h.1, hxy_nonneg]
        have h2zsq : (2 * z) ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith
        have h2zabs : |2 * z| ≤ 3 := abs_le_of_sq_le_sq h2zsq (by norm_num)
        have hzle : z ≤ 3 / 2 := by
          have := (abs_le.mp h2zabs).2
          linarith
        exact ⟨hz0, hzle⟩
      rw [Set.indicator_of_notMem hnot]
    rw [hzero]
    simp

private noncomputable def c8 : ℝ := 3 / Real.sqrt 5

private lemma c8_nonneg : 0 ≤ c8 := by
  unfold c8
  positivity

private lemma c8_le : c8 ≤ 3 / 2 := by
  unfold c8
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
  have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  linarith

private lemma c8_sq : c8 ^ 2 = 9 / 5 := by
  unfold c8
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private lemma min8_left {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) c8) :
    min (9 - 4 * z ^ 2) (z ^ 2) = z ^ 2 := by
  rw [min_eq_right]
  have hz2 : z ^ 2 ≤ c8 ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
  rw [c8_sq] at hz2
  linarith

private lemma min8_right {z : ℝ} (hz : z ∈ Set.Icc c8 (3 / 2)) :
    min (9 - 4 * z ^ 2) (z ^ 2) = 9 - 4 * z ^ 2 := by
  rw [min_eq_left]
  have hz2 : c8 ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ c8_nonneg hz.1 2
  rw [c8_sq] at hz2
  linarith

private lemma outer8_integral :
    (∫ z in (0 : ℝ)..(3 / 2), Real.pi * min (9 - 4 * z ^ 2) (z ^ 2)) =
      Real.pi * (9 - 18 / Real.sqrt 5) := by
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have h0c : (0 : ℝ) ≤ c8 := c8_nonneg
  have hc : c8 ≤ 3 / 2 := c8_le
  have hcont : Continuous fun z : ℝ => min (9 - 4 * z ^ 2) (z ^ 2) := by fun_prop
  have hI0c : IntervalIntegrable (fun z : ℝ => min (9 - 4 * z ^ 2) (z ^ 2))
      volume 0 c8 := hcont.intervalIntegrable _ _
  have hIc : IntervalIntegrable (fun z : ℝ => min (9 - 4 * z ^ 2) (z ^ 2))
      volume c8 (3 / 2) := hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI0c hIc]
  have hfirst : (∫ z in (0 : ℝ)..c8, min (9 - 4 * z ^ 2) (z ^ 2)) =
      ∫ z in (0 : ℝ)..c8, z ^ 2 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le h0c] at hz
    exact min8_left hz
  have hsecond : (∫ z in c8..(3 / 2), min (9 - 4 * z ^ 2) (z ^ 2)) =
      ∫ z in c8..(3 / 2), (9 - 4 * z ^ 2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc] at hz
    exact min8_right hz
  rw [hfirst, hsecond]
  have hpow0 : (∫ z in (0 : ℝ)..c8, z ^ 2) = c8 ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
  have hline_int : (∫ z in c8..(3 / 2), (9 - 4 * z ^ 2)) =
      9 * (3 / 2 - c8) - 4 * (((3 / 2) ^ 3 - c8 ^ 3) / 3) := by
    have hI9 : IntervalIntegrable (fun _ : ℝ => (9 : ℝ)) volume c8 (3 / 2) :=
      intervalIntegrable_const
    have hI4 : IntervalIntegrable (fun z : ℝ => 4 * z ^ 2) volume c8 (3 / 2) := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_sub hI9 hI4, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    ring
  rw [hpow0, hline_int]
  have hc3 : c8 ^ 3 = c8 * (9 / 5) := by
    rw [show c8 ^ 3 = c8 * c8 ^ 2 by ring, c8_sq]
  have hceq : 6 * c8 = 18 / Real.sqrt 5 := by
    unfold c8
    ring
  rw [hc3]
  norm_num
  linarith [hceq]

theorem p8 : p8_stmt := by
  unfold p8_stmt
  rw [volume8_eq_D8]
  calc
    (∫ q in D8, (1 : ℝ)) =
        ∫ z : ℝ, (∫ xy : ℝ × ℝ,
          D8.indicator (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (z, xy)) :=
      integral_D8_eq_iterated
    _ = ∫ z : ℝ, (if z ∈ Set.Icc (0 : ℝ) (3 / 2) then
          Real.pi * min (9 - 4 * z ^ 2) (z ^ 2) else 0) := by
      congr 1
      funext z
      exact inner8_eq z
    _ = ∫ z in Set.Icc (0 : ℝ) (3 / 2),
          Real.pi * min (9 - 4 * z ^ 2) (z ^ 2) := by
      have hfun : (fun z : ℝ => if z ∈ Set.Icc (0 : ℝ) (3 / 2) then
            Real.pi * min (9 - 4 * z ^ 2) (z ^ 2) else 0) =
          (Set.Icc (0 : ℝ) (3 / 2)).indicator
            (fun z : ℝ => Real.pi * min (9 - 4 * z ^ 2) (z ^ 2)) := by
        funext z
        by_cases hz : z ∈ Set.Icc (0 : ℝ) (3 / 2) <;> simp [Set.indicator, hz]
      rw [hfun, integral_indicator measurableSet_Icc]
    _ = ∫ z in (0 : ℝ)..(3 / 2), Real.pi * min (9 - 4 * z ^ 2) (z ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    _ = Real.pi * (9 - 18 / Real.sqrt 5) := outer8_integral

end

end awesome_exams.ma127.final.y2023_fall.p8
