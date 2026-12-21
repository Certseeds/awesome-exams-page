module

public import awesome_exams.ma127.final.y2023_spring.p5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p5

open MeasureTheory Filter Set
open scoped Topology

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
  funext p
  rfl

private lemma theta_one :
    (∫ _θ : ℝ, (1 : ℝ) ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 2 * Real.pi := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

private lemma theta_cos_zero :
    (∫ θ : ℝ, Real.cos θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi) ≤ Real.pi)]
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt Real.sin (Real.cos x) x := fun x _ => Real.hasDerivAt_sin x
  have hint : IntervalIntegrable Real.cos volume (-Real.pi) Real.pi :=
    Real.continuous_cos.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma theta_sin_zero :
    (∫ θ : ℝ, Real.sin θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi) ≤ Real.pi)]
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin x) x := by
    intro x _
    have h := (Real.hasDerivAt_cos x).neg
    convert h using 1
    simp
  have hint : IntervalIntegrable Real.sin volume (-Real.pi) Real.pi :=
    Real.continuous_sin.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp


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

private lemma disk_coord1_zero (R : ℝ) (hR : 0 ≤ R) :
    (∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}, q.1) = 0 := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  have hSmeas : MeasurableSet S := disk_measurable R
  have hstep1 : (∫ q in S, q.1) = ∫ q : ℝ × ℝ, S.indicator (fun q => q.1) q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, q.1) = 0
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator (fun q => q.1) q) =
      ∫ p in polarCoord.target, p.1 • S.indicator (fun q => q.1) (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator (fun q => q.1))).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator (fun q => q.1) (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.cos p.2)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator (fun q : ℝ × ℝ => q.1) (polarCoord.symm p) =
      (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.cos p.2
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hx : (polarCoord.symm p).1 = p.1 * Real.cos p.2 := by rw [polarCoord_symm_apply]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ R := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - R), hrpos, h, hR]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le, hR]
    by_cases hle : p.1 ≤ R
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem, hx]
      simp [hle]
      ring
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.cos p.2) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ R then r ^ 2 else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ R then r ^ 2 else 0)) (fun θ : ℝ => Real.cos θ)
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have htheta : (∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ) = 0 := by
    exact theta_cos_zero
  rw [htheta, mul_zero]

private lemma disk_coord2_zero (R : ℝ) (hR : 0 ≤ R) :
    (∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}, q.2) = 0 := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  have hSmeas : MeasurableSet S := disk_measurable R
  have hstep1 : (∫ q in S, q.2) = ∫ q : ℝ × ℝ, S.indicator (fun q => q.2) q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, q.2) = 0
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator (fun q => q.2) q) =
      ∫ p in polarCoord.target, p.1 • S.indicator (fun q => q.2) (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator (fun q => q.2))).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator (fun q => q.2) (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.sin p.2)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator (fun q : ℝ × ℝ => q.2) (polarCoord.symm p) =
      (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.sin p.2
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hy : (polarCoord.symm p).2 = p.1 * Real.sin p.2 := by rw [polarCoord_symm_apply]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ R := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - R), hrpos, h, hR]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le, hR]
    by_cases hle : p.1 ≤ R
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem, hy]
      simp [hle]
      ring
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ R then p.1 ^ 2 else 0) * Real.sin p.2) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ R then r ^ 2 else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, Real.sin θ := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ R then r ^ 2 else 0)) (fun θ : ℝ => Real.sin θ)
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have htheta : (∫ θ in Ioo (-Real.pi) Real.pi, Real.sin θ) = 0 := by
    exact theta_sin_zero
  rw [htheta, mul_zero]



private noncomputable def D5 : Set (ℝ × (ℝ × ℝ)) :=
  {q | 0 ≤ q.1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 - q.1 ^ 2}

private lemma preimage_D5 : E3 ⁻¹' D5 = hemisphere5 := by
  ext p
  simp only [mem_preimage, D5, hemisphere5, mem_ofPred_eq]
  rw [E3_apply_1 p, E3_apply_2_1 p, E3_apply_2_2 p]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, h0⟩
  · rintro ⟨h1, h0⟩
    exact ⟨h0, by linarith⟩

private lemma D5_measurable : MeasurableSet D5 := by
  have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have h3 : Continuous fun q : ℝ × (ℝ × ℝ) => 1 - q.1 ^ 2 := by fun_prop
  exact (measurableSet_le measurable_const h1.measurable).inter
    (measurableSet_le h2.measurable h3.measurable)

private def box5 : Set (ℝ × (ℝ × ℝ)) :=
  Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)

private lemma box5_compact : IsCompact box5 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma box5_measurable : MeasurableSet box5 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma D5_subset_box : D5 ⊆ box5 := by
  intro q hq
  rcases hq with ⟨hq0, hq1⟩
  have hn : 0 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 := by positivity
  have hq1sq : q.1 ^ 2 ≤ 1 := by linarith
  have hq1abs : |q.1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    simpa using hq1sq
  have hq1 : q.1 ≤ 1 := (abs_le.mp hq1abs).2
  have hx2 : q.2.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2.2]
  have hy2 : q.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2.1]
  have hx : -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
    have h1 : |q.2.1| ≤ 1 := (sq_le_one_iff_abs_le_one q.2.1).mp hx2
    exact abs_le.mp h1
  have hy : -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
    have h1 : |q.2.2| ≤ 1 := (sq_le_one_iff_abs_le_one q.2.2).mp hy2
    exact abs_le.mp h1
  exact ⟨⟨hq0, hq1⟩, ⟨hx, hy⟩⟩



private lemma integral_D5_eq_iterated (F : ℝ × (ℝ × ℝ) → ℝ)
    (hFmeas : Measurable F) (hFbd : ∀ q, q ∈ D5 → |F q| ≤ 1) :
    (∫ q in D5, F q) =
      ∫ z : ℝ, (∫ xy : ℝ × ℝ, D5.indicator F (z, xy)) := by
  have hDmeas := D5_measurable
  rw [← integral_indicator hDmeas]
  have hmeasInd : Measurable (D5.indicator F) := hFmeas.indicator hDmeas
  have hboundInd : ∀ q, ‖D5.indicator F q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D5
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact hFbd q hq
    · rw [Set.indicator_of_notMem hq, norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box5) := by
    rw [isFiniteMeasure_restrict]
    exact box5_compact.measure_lt_top.ne
  have hIntB : Integrable (D5.indicator F)
      ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box5) :=
    Integrable.of_bound hmeasInd.aestronglyMeasurable 1 (Eventually.of_forall hboundInd)
  have hEqFun : box5.indicator (D5.indicator F) = D5.indicator F := by
    funext q
    by_cases hq : q ∈ D5
    · rw [Set.indicator_of_mem (D5_subset_box hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hb : q ∈ box5
      · rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hq]
      · rw [Set.indicator_of_notMem hb]
  have hIntBox : Integrable (box5.indicator (D5.indicator F))
      (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff box5_measurable).mpr hIntB
  have hIntGlobal : Integrable (D5.indicator F) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable (D5.indicator F)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntGlobal
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (f := D5.indicator F) hIntProd]

private lemma setIntegral_hemisphere_eq (F : (Fin 3 → ℝ) → ℝ)
    (G : ℝ × (ℝ × ℝ) → ℝ) (hFG : ∀ p, F p = G (E3 p)) :
    (∫ p in hemisphere5, F p) = ∫ q in D5, G q := by
  have hmeas : MeasurableSet hemisphere5 := by
    rw [← preimage_D5]
    exact D5_measurable.preimage E3.measurable
  have h := E3_mp.setIntegral_preimage_emb E3.measurableEmbedding G D5
  rw [preimage_D5] at h
  rw [← h]
  refine setIntegral_congr_fun hmeas ?_
  intro p _
  exact hFG p

private noncomputable def slice5 (z : ℝ) : Set (ℝ × ℝ) := {q | (z, q) ∈ D5}

private lemma slice5_measurable (z : ℝ) : MeasurableSet (slice5 z) := by
  have hcont : Continuous fun q : ℝ × ℝ => (z, q) :=
    continuous_const.prodMk continuous_id
  exact D5_measurable.preimage hcont.measurable

private lemma slice5_eq_disk {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    slice5 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1 - z ^ 2} := by
  ext q
  simp only [slice5, D5, mem_ofPred_eq]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨le_of_lt hz.1, h⟩

private lemma slice5_empty_of_notMem_Icc {z : ℝ} (hz : z ∉ Set.Icc (0 : ℝ) 1) :
    slice5 z = ∅ := by
  have hcases : z < 0 ∨ 1 < z := by
    rcases lt_trichotomy z 0 with hlt | h0 | hgt
    · exact Or.inl hlt
    · exfalso
      exact hz ⟨le_of_eq h0.symm, by rw [h0]; norm_num⟩
    · right
      by_contra hle
      exact hz ⟨le_of_lt hgt, le_of_not_gt hle⟩
  ext q
  simp only [slice5, D5, mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  rcases hcases with hlt | hgt
  · linarith [h.1]
  · have hn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
    nlinarith [h.2, hgt]

private lemma slice5_coord_zero_of_notMem_Ioo {z : ℝ}
    (hz : z ∉ Set.Ioo (0 : ℝ) 1) (hz0 : z ≠ 0) :
    ∀ xy : ℝ × ℝ, (z, xy) ∈ D5 → xy.1 = 0 ∧ xy.2 = 0 := by
  intro xy h
  have hz_cases : z < 0 ∨ 0 < z := lt_or_gt_of_ne hz0
  rcases hz_cases with hneg | hpos
  · linarith [h.1]
  · by_cases hlt : z < 1
    · exact absurd ⟨hpos, hlt⟩ hz
    · have hle : 1 ≤ z := le_of_not_gt hlt
      have hz2_ge : (1 : ℝ) ≤ z ^ 2 := by
        have hz_nonneg : 0 ≤ z := le_of_lt hpos
        nlinarith [sq_nonneg (z - 1), hle]
      have hsum_nonneg : 0 ≤ xy.1 ^ 2 + xy.2 ^ 2 := by positivity
      have hsum_le : xy.1 ^ 2 + xy.2 ^ 2 ≤ 0 := by linarith [h.2, hz2_ge]
      have hsum_zero : xy.1 ^ 2 + xy.2 ^ 2 = 0 := le_antisymm hsum_le hsum_nonneg
      have h1 : xy.1 ^ 2 = 0 := by nlinarith [sq_nonneg xy.1, sq_nonneg xy.2]
      have h2 : xy.2 ^ 2 = 0 := by nlinarith [sq_nonneg xy.1, sq_nonneg xy.2]
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩

private noncomputable def innerVol5 (z : ℝ) : ℝ :=
  ∫ xy : ℝ × ℝ, D5.indicator (fun _ => (1 : ℝ)) (z, xy)

private lemma innerVol5_eq (z : ℝ) :
    innerVol5 z = (Set.Icc (0 : ℝ) 1).indicator (fun z : ℝ => Real.pi * (1 - z ^ 2)) z := by
  have hfun : (fun xy : ℝ × ℝ => D5.indicator (fun _ => (1 : ℝ)) (z, xy)) =
      (slice5 z).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    funext xy
    by_cases h : (z, xy) ∈ D5
    · have h' : xy ∈ slice5 z := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : xy ∉ slice5 z := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [innerVol5, hfun, integral_indicator (slice5_measurable z)]
  by_cases hIcc : z ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hIcc]
    have hz0 : 0 ≤ z := hIcc.1
    have hz1 : z ≤ 1 := hIcc.2
    have hrad : 0 ≤ 1 - z ^ 2 := by
      have : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z - 1), hz0, hz1]
      linarith
    let R : ℝ := Real.sqrt (1 - z ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hrad
    have hset : slice5 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      ext q
      simp only [slice5, D5, mem_ofPred_eq, hR2]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hz0, h⟩
    rw [hset, disk_area R hR, hR2]
  · rw [Set.indicator_of_notMem hIcc]
    have hsub := slice5_empty_of_notMem_Icc hIcc
    rw [hsub]
    simp

private lemma inner_mass5 (z : ℝ) :
    (∫ xy : ℝ × ℝ, D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
      z * innerVol5 z := by
  have hfun : (fun xy : ℝ × ℝ => D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
      fun xy : ℝ × ℝ => z * D5.indicator (fun _ => (1 : ℝ)) (z, xy) := by
    funext xy
    by_cases h : (z, xy) ∈ D5
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hfun, integral_const_mul]
  rfl

private lemma inner_moment2 (z : ℝ) :
    (∫ xy : ℝ × ℝ, D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) (z, xy)) =
      z ^ 2 * innerVol5 z := by
  have hfun : (fun xy : ℝ × ℝ => D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) (z, xy)) =
      fun xy : ℝ × ℝ => z ^ 2 * D5.indicator (fun _ => (1 : ℝ)) (z, xy) := by
    funext xy
    by_cases h : (z, xy) ∈ D5
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hfun, integral_const_mul]
  rfl

private lemma inner_moment0 (z : ℝ) :
    (∫ xy : ℝ × ℝ,
      D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) (z, xy)) = 0 := by
  by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
  · have hsub := slice5_eq_disk hz
    have hrad : 0 ≤ 1 - z ^ 2 := by
      have hz0 : 0 ≤ z := le_of_lt hz.1
      have hz1 : z ≤ 1 := le_of_lt hz.2
      nlinarith [sq_nonneg (z - 1), hz0, hz1]
    let R : ℝ := Real.sqrt (1 - z ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hrad
    have hset : slice5 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      rw [hsub, hR2]
    have hfun : (fun xy : ℝ × ℝ =>
        D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) (z, xy)) =
        fun xy : ℝ × ℝ => z * (slice5 z).indicator (fun xy : ℝ × ℝ => xy.1) xy := by
      funext xy
      by_cases h : (z, xy) ∈ D5
      · have h' : xy ∈ slice5 z := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        ring
      · have h' : xy ∉ slice5 z := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
    have hmeas_set : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      exact measurableSet_le (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
        measurable_const
    rw [hfun, integral_const_mul, hset, integral_indicator hmeas_set]
    rw [disk_coord1_zero R hR, mul_zero]
  · by_cases hz0 : z = 0
    · subst hz0
      have hzero : (fun xy : ℝ × ℝ =>
          D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) (0, xy)) = 0 := by
        funext xy
        by_cases h : ((0 : ℝ), xy) ∈ D5
        · rw [Set.indicator_of_mem h]
          simp
        · rw [Set.indicator_of_notMem h]
          rfl
      rw [hzero]
      simp
    · have hzero : (fun xy : ℝ × ℝ =>
          D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) (z, xy)) = 0 := by
        funext xy
        by_cases hmem : (z, xy) ∈ D5
        · rw [Set.indicator_of_mem hmem]
          have hcoord := slice5_coord_zero_of_notMem_Ioo hz hz0 xy hmem
          simp [hcoord.1]
        · rw [Set.indicator_of_notMem hmem]
          rfl
      rw [hzero]
      simp

private lemma inner_moment1 (z : ℝ) :
    (∫ xy : ℝ × ℝ,
      D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) (z, xy)) = 0 := by
  by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
  · have hsub := slice5_eq_disk hz
    have hrad : 0 ≤ 1 - z ^ 2 := by
      have hz0 : 0 ≤ z := le_of_lt hz.1
      have hz1 : z ≤ 1 := le_of_lt hz.2
      nlinarith [sq_nonneg (z - 1), hz0, hz1]
    let R : ℝ := Real.sqrt (1 - z ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hrad
    have hset : slice5 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      rw [hsub, hR2]
    have hfun : (fun xy : ℝ × ℝ =>
        D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) (z, xy)) =
        fun xy : ℝ × ℝ => z * (slice5 z).indicator (fun xy : ℝ × ℝ => xy.2) xy := by
      funext xy
      by_cases h : (z, xy) ∈ D5
      · have h' : xy ∈ slice5 z := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        ring
      · have h' : xy ∉ slice5 z := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
    have hmeas_set : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      exact measurableSet_le (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
        measurable_const
    rw [hfun, integral_const_mul, hset, integral_indicator hmeas_set]
    rw [disk_coord2_zero R hR, mul_zero]
  · by_cases hz0 : z = 0
    · subst hz0
      have hzero : (fun xy : ℝ × ℝ =>
          D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) (0, xy)) = 0 := by
        funext xy
        by_cases h : ((0 : ℝ), xy) ∈ D5
        · rw [Set.indicator_of_mem h]
          simp
        · rw [Set.indicator_of_notMem h]
          rfl
      rw [hzero]
      simp
    · have hzero : (fun xy : ℝ × ℝ =>
          D5.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) (z, xy)) = 0 := by
        funext xy
        by_cases hmem : (z, xy) ∈ D5
        · rw [Set.indicator_of_mem hmem]
          have hcoord := slice5_coord_zero_of_notMem_Ioo hz hz0 xy hmem
          simp [hcoord.2]
        · rw [Set.indicator_of_notMem hmem]
          rfl
      rw [hzero]
      simp

private lemma interval_int_one_sub_sq :
    (∫ z in (0 : ℝ)..1, Real.pi * (z * (1 - z ^ 2))) = Real.pi / 4 := by
  have hcont1 : Continuous fun z : ℝ => z := continuous_id
  have hcont2 : Continuous fun z : ℝ => z ^ 2 := by fun_prop
  have hcont : Continuous fun z : ℝ => Real.pi * (z * (1 - z ^ 2)) := by fun_prop
  have hfun : (fun z : ℝ => Real.pi * (z * (1 - z ^ 2))) =
      fun z : ℝ => Real.pi * z - Real.pi * z ^ 3 := by
    funext z; ring
  rw [hfun]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun z : ℝ => Real.pi * z).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun z : ℝ => Real.pi * z ^ 3).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_id, integral_pow]
  norm_num
  ring

private lemma interval_int_z2_one_sub_sq :
    (∫ z in (0 : ℝ)..1, Real.pi * (z ^ 2 * (1 - z ^ 2))) = 2 * Real.pi / 15 := by
  have hfun : (fun z : ℝ => Real.pi * (z ^ 2 * (1 - z ^ 2))) =
      fun z : ℝ => Real.pi * z ^ 2 - Real.pi * z ^ 4 := by
    funext z; ring
  rw [hfun]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun z : ℝ => Real.pi * z ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun z : ℝ => Real.pi * z ^ 4).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_pow, integral_pow]
  norm_num
  ring


private lemma D5_bounds {q : ℝ × (ℝ × ℝ)} (hq : q ∈ D5) :
    0 ≤ q.1 ∧ q.1 ≤ 1 ∧ |q.2.1| ≤ 1 ∧ |q.2.2| ≤ 1 := by
  rcases hq with ⟨hq1, hq2⟩
  have hq1_sq : q.1 ^ 2 ≤ 1 := by
    nlinarith [hq2, sq_nonneg q.2.1, sq_nonneg q.2.2]
  have hq1_le : q.1 ≤ 1 := by
    nlinarith [sq_nonneg (q.1 - 1), hq1, hq1_sq]
  have hx_sq : q.2.1 ^ 2 ≤ 1 := by
    nlinarith [hq2, sq_nonneg q.1, sq_nonneg q.2.2]
  have hy_sq : q.2.2 ^ 2 ≤ 1 := by
    nlinarith [hq2, sq_nonneg q.1, sq_nonneg q.2.1]
  exact ⟨hq1, hq1_le, (sq_le_one_iff_abs_le_one q.2.1).mp hx_sq,
    (sq_le_one_iff_abs_le_one q.2.2).mp hy_sq⟩

private lemma mass5_eq : mass5 = Real.pi / 4 := by
  unfold mass5
  have hFG : ∀ p : P3,
      p 2 = (fun q : ℝ × (ℝ × ℝ) => q.1) (E3 p) := by
    intro p
    simp [E3_apply_1]
  rw [setIntegral_hemisphere_eq (fun p => p 2)
    (fun q : ℝ × (ℝ × ℝ) => q.1) hFG]
  have hmeas : Measurable fun q : ℝ × (ℝ × ℝ) => q.1 := measurable_fst
  have hbd : ∀ q, q ∈ D5 → |(fun q : ℝ × (ℝ × ℝ) => q.1) q| ≤ 1 := by
    intro q hq
    have hb := D5_bounds hq
    rw [abs_of_nonneg hb.1]
    exact hb.2.1
  rw [integral_D5_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.1) hmeas hbd]
  simp_rw [inner_mass5, innerVol5_eq]
  have hfun2 : (fun z : ℝ =>
      z * (Set.Icc (0 : ℝ) 1).indicator (fun z : ℝ => Real.pi * (1 - z ^ 2)) z) =
      (Set.Icc (0 : ℝ) 1).indicator (fun z : ℝ => Real.pi * (z * (1 - z ^ 2))) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  rw [hfun2, integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact interval_int_one_sub_sq

private lemma moment5_two_eq : moment5 2 = 2 * Real.pi / 15 := by
  unfold moment5
  have hFG : ∀ p : P3,
      p 2 * p 2 = (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) (E3 p) := by
    intro p
    simp [E3_apply_1]
    ring
  rw [setIntegral_hemisphere_eq (fun p : P3 => p 2 * p 2)
    (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) hFG]
  have hmeas : Measurable fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2 := by
    fun_prop
  have hbd : ∀ q, q ∈ D5 → |(fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) q| ≤ 1 := by
    intro q hq
    have hb := D5_bounds hq
    have hsq : q.1 ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hb.1 hb.2.1 2
    rw [abs_of_nonneg (sq_nonneg q.1)]
    exact hsq
  rw [integral_D5_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) hmeas hbd]
  simp_rw [inner_moment2, innerVol5_eq]
  have hfun2 : (fun z : ℝ =>
      z ^ 2 * (Set.Icc (0 : ℝ) 1).indicator (fun z : ℝ => Real.pi * (1 - z ^ 2)) z) =
      (Set.Icc (0 : ℝ) 1).indicator (fun z : ℝ => Real.pi * (z ^ 2 * (1 - z ^ 2))) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  rw [hfun2, integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact interval_int_z2_one_sub_sq

private lemma moment5_zero_eq : moment5 0 = 0 := by
  unfold moment5
  have hFG : ∀ p : P3,
      p 0 * p 2 = (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) (E3 p) := by
    intro p
    simp [E3_apply_2_1, E3_apply_1]
  rw [setIntegral_hemisphere_eq (fun p : P3 => p 0 * p 2)
    (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) hFG]
  have hmeas : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1 := by
    exact (measurable_fst.comp measurable_snd).mul measurable_fst
  have hbd : ∀ q, q ∈ D5 →
      |(fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) q| ≤ 1 := by
    intro q hq
    have hb := D5_bounds hq
    have hqabs : |q.1| ≤ 1 := by
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    have hmul := mul_le_mul hb.2.2.1 hqabs (abs_nonneg q.1)
      (by norm_num : (0 : ℝ) ≤ 1)
    rw [abs_mul]
    simpa using hmul
  rw [integral_D5_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.1) hmeas hbd]
  simp_rw [inner_moment0]
  simp

private lemma moment5_one_eq : moment5 1 = 0 := by
  unfold moment5
  have hFG : ∀ p : P3,
      p 1 * p 2 = (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) (E3 p) := by
    intro p
    simp [E3_apply_2_2, E3_apply_1]
  rw [setIntegral_hemisphere_eq (fun p : P3 => p 1 * p 2)
    (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) hFG]
  have hmeas : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1 := by
    exact (measurable_snd.comp measurable_snd).mul measurable_fst
  have hbd : ∀ q, q ∈ D5 →
      |(fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) q| ≤ 1 := by
    intro q hq
    have hb := D5_bounds hq
    have hqabs : |q.1| ≤ 1 := by
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    have hmul := mul_le_mul hb.2.2.2 hqabs (abs_nonneg q.1)
      (by norm_num : (0 : ℝ) ≤ 1)
    rw [abs_mul]
    simpa using hmul
  rw [integral_D5_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.2.2 * q.1) hmeas hbd]
  simp_rw [inner_moment1]
  simp

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have hmass : mass5 = Real.pi / 4 := mass5_eq
  have hm0 : moment5 0 = 0 := moment5_zero_eq
  have hm1 : moment5 1 = 0 := moment5_one_eq
  have hm2 : moment5 2 = 2 * Real.pi / 15 := moment5_two_eq
  have hmass_pos : 0 < mass5 := by
    rw [hmass]
    exact div_pos Real.pi_pos (by norm_num)
  refine ⟨hmass_pos, ?_, ?_, ?_⟩
  · unfold centroid5
    rw [hm0, hmass]
    simp
  · unfold centroid5
    rw [hm1, hmass]
    simp
  · unfold centroid5
    rw [hm2, hmass]
    field_simp
    ring

end
end awesome_exams.ma127.final.y2023_spring.p5
