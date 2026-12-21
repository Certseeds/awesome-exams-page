module

public import awesome_exams.ma127.final.y2022_spring.p7.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p7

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
  rfl

private noncomputable def D7 : Set (ℝ × (ℝ × ℝ)) :=
  {q | Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ q.1 ∧
    q.1 ≤ Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2)}

private lemma preimage_D7 : E3 ⁻¹' D7 = region7 := by
  ext p
  simp only [mem_preimage, D7, region7, mem_ofPred_eq]
  rw [E3_apply_1 p, E3_apply_2_1 p, E3_apply_2_2 p]

private lemma D7_measurable : MeasurableSet D7 := by
  have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
  have h2 : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
  have h3 : Continuous fun q : ℝ × (ℝ × ℝ) => Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) := by fun_prop
  exact (measurableSet_le h1.measurable h2.measurable).inter
    (measurableSet_le h2.measurable h3.measurable)

private def box7 : Set (ℝ × (ℝ × ℝ)) :=
  Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)

private lemma box7_compact : IsCompact box7 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma box7_measurable : MeasurableSet box7 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma D7_subset_box : D7 ⊆ box7 := by
  intro q hq
  rcases hq with ⟨h1, h2⟩
  have hsqrt_le := (Real.sqrt_le_iff.mp h1)
  have hz0 : 0 ≤ q.1 := hsqrt_le.1
  have hz1 : q.1 ≤ 1 := by
    have hle : Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) ≤ (1 : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
      have : q.2.1 ^ 2 + q.2.2 ^ 2 ≥ 0 := by positivity
      linarith
    linarith
  have hr2z2 : q.2.1 ^ 2 + q.2.2 ^ 2 ≤ q.1 ^ 2 := hsqrt_le.2
  have hzsq : q.1 ^ 2 ≤ 1 := by nlinarith
  have hx2 : q.2.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2.2]
  have hy2 : q.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2.1]
  have hx : -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
    have hsq : q.2.1 ^ 2 = |q.2.1| ^ 2 := (sq_abs q.2.1).symm
    have habs : |q.2.1| ≤ 1 := by
      nlinarith [abs_nonneg q.2.1]
    exact abs_le.mp habs
  have hy : -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
    have hsq : q.2.2 ^ 2 = |q.2.2| ^ 2 := (sq_abs q.2.2).symm
    have habs : |q.2.2| ≤ 1 := by
      nlinarith [abs_nonneg q.2.2]
    exact abs_le.mp habs
  exact ⟨⟨hz0, hz1⟩, ⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩⟩⟩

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

private lemma integral_D7_eq_iterated (F : ℝ × (ℝ × ℝ) → ℝ)
    (hFmeas : Measurable F) (hFbd : ∀ q, q ∈ D7 → |F q| ≤ 1) :
    (∫ q in D7, F q) =
      ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator F (z, xy)) := by
  have hDmeas := D7_measurable
  rw [← integral_indicator hDmeas]
  have hmeasInd : Measurable (D7.indicator F) := hFmeas.indicator hDmeas
  have hboundInd : ∀ q, ‖D7.indicator F q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D7
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact hFbd q hq
    · rw [Set.indicator_of_notMem hq, norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box7) := by
    rw [isFiniteMeasure_restrict]
    exact box7_compact.measure_lt_top.ne
  have hIntB : Integrable (D7.indicator F)
      ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box7) :=
    Integrable.of_bound hmeasInd.aestronglyMeasurable 1 (Eventually.of_forall hboundInd)
  have hEqFun : box7.indicator (D7.indicator F) = D7.indicator F := by
    funext q
    by_cases hq : q ∈ D7
    · rw [Set.indicator_of_mem (D7_subset_box hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hb : q ∈ box7
      · rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hq]
      · rw [Set.indicator_of_notMem hb]
  have hIntBox : Integrable (box7.indicator (D7.indicator F))
      (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff box7_measurable).mpr hIntB
  have hIntGlobal : Integrable (D7.indicator F) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable (D7.indicator F)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntGlobal
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (f := D7.indicator F) hIntProd]

private noncomputable def slice7 (z : ℝ) : Set (ℝ × ℝ) := {q | (z, q) ∈ D7}

private lemma slice7_measurable (z : ℝ) : MeasurableSet (slice7 z) := by
  have hcont : Continuous fun q : ℝ × ℝ => (z, q) :=
    continuous_const.prodMk continuous_id
  exact D7_measurable.preimage hcont.measurable

private lemma slice7_eq_ball (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    slice7 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ min (z ^ 2) (1 - z ^ 2)} := by
  ext q
  simp only [slice7, mem_ofPred_eq, D7]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    have hzpos : 0 < z := hz.1
    have hsqrt_le := Real.sqrt_le_iff.mp h1
    have h2' : z ≤ Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2)) := by
      simpa only [sub_sub] using h2
    have hz2 : z ^ 2 ≤ 1 - (q.1 ^ 2 + q.2 ^ 2) := (Real.le_sqrt' hzpos).mp h2'
    exact le_min hsqrt_le.2 (by linarith)
  · intro hle
    have hzpos : 0 < z := hz.1
    have h1 : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ z := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, (le_min_iff.mp hle).1⟩
    have h2 : z ≤ Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) := by
      have hle2 : z ^ 2 ≤ 1 - q.1 ^ 2 - q.2 ^ 2 := by
        have := (le_min_iff.mp hle).2
        linarith
      calc
        z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hzpos.le).symm
        _ ≤ Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) := Real.sqrt_le_sqrt hle2
    exact ⟨h1, h2⟩

private lemma volume_slice7_zero {z : ℝ} (hz : z ∉ Set.Ioo (0 : ℝ) 1) :
    (volume : Measure (ℝ × ℝ)) (slice7 z) = 0 := by
  have hcases : z ≤ 0 ∨ 1 ≤ z := by
    rcases le_or_gt z 0 with hle | hpos
    · exact Or.inl hle
    · exact Or.inr (le_of_not_gt fun h1 => hz ⟨hpos, h1⟩)
  have hsub : slice7 z ⊆ {(0 : ℝ × ℝ)} := by
    intro q hq
    simp only [slice7, mem_ofPred_eq, D7] at hq
    have h12 : q.1 = 0 ∧ q.2 = 0 := by
      rcases hcases with hle0 | hge1
      · have hs : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) = 0 :=
          le_antisymm (le_trans hq.1 hle0) (Real.sqrt_nonneg _)
        have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q.1 ^ 2 + q.2 ^ 2)
        have hr2 : q.1 ^ 2 + q.2 ^ 2 = 0 := by nlinarith
        exact ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2],
          by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩
      · have hsqrt_le1 : Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]
          nlinarith [sq_nonneg q.1, sq_nonneg q.2]
        have hz1 : z ≤ 1 := le_trans hq.2 hsqrt_le1
        have hzeq : z = 1 := le_antisymm hz1 hge1
        have hsqrt_eq1 : Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) = 1 :=
          le_antisymm hsqrt_le1 (hzeq ▸ hq.2)
        have harg := Real.sqrt_eq_one.mp hsqrt_eq1
        exact ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2],
          by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩
    ext <;> simp [h12.1, h12.2]
  exact measure_mono_null hsub (measure_singleton (0 : ℝ × ℝ))

private noncomputable def innerVol7 (z : ℝ) : ℝ :=
  ∫ xy : ℝ × ℝ, D7.indicator (fun _ => (1 : ℝ)) (z, xy)

private lemma innerVol7_eq (z : ℝ) :
    innerVol7 z = if z ∈ Set.Ioo (0 : ℝ) 1 then Real.pi * min (z ^ 2) (1 - z ^ 2) else 0 := by
  have hfun : (fun xy : ℝ × ℝ => D7.indicator (fun _ => (1 : ℝ)) (z, xy)) =
      (slice7 z).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    funext xy
    by_cases h : (z, xy) ∈ D7
    · have h' : xy ∈ slice7 z := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : xy ∉ slice7 z := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [innerVol7, hfun, integral_indicator (slice7_measurable z)]
  by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
  · rw [ite_eq_left hz]
    have hmin_nonneg : 0 ≤ min (z ^ 2) (1 - z ^ 2) := by
      apply le_min_iff.mpr
      constructor
      · positivity
      · have h1 : 1 - z > 0 := by linarith [hz.2]
        have h2 : 1 + z > 0 := by linarith [hz.1]
        nlinarith [mul_pos h1 h2]
    let R : ℝ := Real.sqrt (min (z ^ 2) (1 - z ^ 2))
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = min (z ^ 2) (1 - z ^ 2) := Real.sq_sqrt hmin_nonneg
    have hset : slice7 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      rw [slice7_eq_ball z hz, hR2]
    rw [hset, disk_area R hR, hR2]
  · rw [ite_eq_right hz]
    have hzero := volume_slice7_zero hz
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp [Measure.real, hzero]

private lemma slice7_subset_singleton {z : ℝ} (hz : z ∉ Set.Ioo (0 : ℝ) 1) :
    slice7 z ⊆ {(0 : ℝ × ℝ)} := by
  have hcases : z ≤ 0 ∨ 1 ≤ z := by
    rcases le_or_gt z 0 with hle | hpos
    · exact Or.inl hle
    · exact Or.inr (le_of_not_gt fun h1 => hz ⟨hpos, h1⟩)
  intro q hq
  simp only [slice7, mem_ofPred_eq, D7] at hq
  have h12 : q.1 = 0 ∧ q.2 = 0 := by
    rcases hcases with hle0 | hge1
    · have hs : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) = 0 :=
        le_antisymm (le_trans hq.1 hle0) (Real.sqrt_nonneg _)
      have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q.1 ^ 2 + q.2 ^ 2)
      have hr2 : q.1 ^ 2 + q.2 ^ 2 = 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2],
        by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩
    · have hsqrt_le1 : Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have hz1 : z ≤ 1 := le_trans hq.2 hsqrt_le1
      have hzeq : z = 1 := le_antisymm hz1 hge1
      have hsqrt_eq1 : Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) = 1 :=
        le_antisymm hsqrt_le1 (hzeq ▸ hq.2)
      have harg := Real.sqrt_eq_one.mp hsqrt_eq1
      exact ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2],
        by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩
  ext <;> simp [h12.1, h12.2]

private lemma innerVol7_indicator :
    innerVol7 = (Set.Ioc (0 : ℝ) 1).indicator
      (fun z : ℝ => Real.pi * min (z ^ 2) (1 - z ^ 2)) := by
  funext z
  rw [innerVol7_eq]
  by_cases hIoc : z ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hIoc]
    have hzpos : 0 < z := hIoc.1
    by_cases hlt : z < 1
    · have hIoo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hzpos, hlt⟩
      rw [ite_eq_left hIoo]
    · have hzeq : z = 1 := le_antisymm hIoc.2 (le_of_not_gt hlt)
      have hnot : z ∉ Set.Ioo (0 : ℝ) 1 := fun h => hlt h.2
      rw [ite_eq_right hnot]
      simp [hzeq]
  · rw [Set.indicator_of_notMem hIoc]
    have hnot : z ∉ Set.Ioo (0 : ℝ) 1 := fun h => hIoc ⟨h.1, h.2.le⟩
    rw [ite_eq_right hnot]

private lemma half_sqrt_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma half_sqrt_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity

private lemma half_sqrt_le_one : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  norm_num

private lemma min_integral :
    (∫ z in (0 : ℝ)..1, min (z ^ 2) (1 - z ^ 2)) =
      2 * (1 / 3 - 1 / (3 * Real.sqrt 2)) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc0 : 0 ≤ c := half_sqrt_pos.le
  have hc1 : c ≤ 1 := half_sqrt_le_one
  have hcsq : c ^ 2 = 1 / 2 := half_sqrt_sq
  have hcont : Continuous fun z : ℝ => min (z ^ 2) (1 - z ^ 2) :=
    (continuous_pow 2).min (continuous_const.sub (continuous_pow 2))
  have hInt0c : IntervalIntegrable (fun z : ℝ => min (z ^ 2) (1 - z ^ 2)) volume (0 : ℝ) c :=
    hcont.intervalIntegrable _ _
  have hIntc1 : IntervalIntegrable (fun z : ℝ => min (z ^ 2) (1 - z ^ 2)) volume c 1 :=
    hcont.intervalIntegrable _ _
  have hsplit : (∫ z in (0 : ℝ)..1, min (z ^ 2) (1 - z ^ 2)) =
      (∫ z in (0 : ℝ)..c, min (z ^ 2) (1 - z ^ 2)) +
        ∫ z in c..1, min (z ^ 2) (1 - z ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hInt0c hIntc1]
  have hfirst : (∫ z in (0 : ℝ)..c, min (z ^ 2) (1 - z ^ 2)) = ∫ z in (0 : ℝ)..c, z ^ 2 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc0] at hz
    have hz0 : 0 ≤ z := hz.1
    have hzc : z ≤ c := hz.2
    have hsq : z ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hz0 hzc 2
    have hmin : z ^ 2 ≤ 1 - z ^ 2 := by nlinarith [hcsq]
    exact min_eq_left hmin
  have hsecond : (∫ z in c..1, min (z ^ 2) (1 - z ^ 2)) = ∫ z in c..1, (1 - z ^ 2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc1] at hz
    have hzc : c ≤ z := hz.1
    have hsq : c ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hc0 hzc 2
    have hmin : 1 - z ^ 2 ≤ z ^ 2 := by nlinarith [hcsq]
    exact min_eq_right hmin
  rw [hsplit, hfirst, hsecond]
  have hpow1 : (∫ z in (0 : ℝ)..c, z ^ 2) = c ^ 3 / 3 := by
    rw [integral_pow]; norm_num
  have hpow2 : (∫ z in c..1, z ^ 2) = (1 - c ^ 3) / 3 := by
    rw [integral_pow]; norm_num
  have hpow_int : IntervalIntegrable (fun z : ℝ => z ^ 2) volume c 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have hconst_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume c 1 :=
    intervalIntegrable_const
  have hsec2 : (∫ z in c..1, (1 - z ^ 2)) = (1 - c) - (1 - c ^ 3) / 3 := by
    rw [intervalIntegral.integral_sub hconst_int hpow_int]
    rw [intervalIntegral.integral_const, smul_eq_mul, hpow2]
    ring
  rw [hpow1, hsec2]
  have hc3 : c ^ 3 = c / 2 := by
    calc c ^ 3 = c * c ^ 2 := by ring
      _ = c * (1 / 2) := by rw [hcsq]
      _ = c / 2 := by ring
  rw [hc3]
  have hc_eq : c = 1 / Real.sqrt 2 := rfl
  rw [hc_eq]
  ring

private lemma z_min_integral :
    (∫ z in (0 : ℝ)..1, z * min (z ^ 2) (1 - z ^ 2)) = 1 / 8 := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc0 : 0 ≤ c := half_sqrt_pos.le
  have hc1 : c ≤ 1 := half_sqrt_le_one
  have hcsq : c ^ 2 = 1 / 2 := half_sqrt_sq
  have hcont : Continuous fun z : ℝ => z * min (z ^ 2) (1 - z ^ 2) :=
    continuous_id.mul ((continuous_pow 2).min (continuous_const.sub (continuous_pow 2)))
  have hInt0c : IntervalIntegrable (fun z : ℝ => z * min (z ^ 2) (1 - z ^ 2)) volume (0 : ℝ) c :=
    hcont.intervalIntegrable _ _
  have hIntc1 : IntervalIntegrable (fun z : ℝ => z * min (z ^ 2) (1 - z ^ 2)) volume c 1 :=
    hcont.intervalIntegrable _ _
  have hsplit : (∫ z in (0 : ℝ)..1, z * min (z ^ 2) (1 - z ^ 2)) =
      (∫ z in (0 : ℝ)..c, z * min (z ^ 2) (1 - z ^ 2)) +
        ∫ z in c..1, z * min (z ^ 2) (1 - z ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hInt0c hIntc1]
  have hfirst : (∫ z in (0 : ℝ)..c, z * min (z ^ 2) (1 - z ^ 2)) =
      ∫ z in (0 : ℝ)..c, z ^ 3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc0] at hz
    have hz0 : 0 ≤ z := hz.1
    have hzc : z ≤ c := hz.2
    have hsq : z ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hz0 hzc 2
    have hmin : z ^ 2 ≤ 1 - z ^ 2 := by nlinarith [hcsq]
    change z * min (z ^ 2) (1 - z ^ 2) = z ^ 3
    rw [min_eq_left hmin]
    ring
  have hsecond : (∫ z in c..1, z * min (z ^ 2) (1 - z ^ 2)) =
      ∫ z in c..1, (z - z ^ 3) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc1] at hz
    have hzc : c ≤ z := hz.1
    have hsq : c ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hc0 hzc 2
    have hmin : 1 - z ^ 2 ≤ z ^ 2 := by nlinarith [hcsq]
    change z * min (z ^ 2) (1 - z ^ 2) = z - z ^ 3
    rw [min_eq_right hmin]
    ring
  rw [hsplit, hfirst, hsecond]
  have hpow1 : (∫ z in (0 : ℝ)..c, z ^ 3) = c ^ 4 / 4 := by
    rw [integral_pow]; norm_num
  have hpow2 : (∫ z in c..1, z ^ 3) = (1 - c ^ 4) / 4 := by
    rw [integral_pow]; norm_num
  have hid_int : IntervalIntegrable (fun z : ℝ => z) volume c 1 :=
    continuous_id.intervalIntegrable _ _
  have hpow_int : IntervalIntegrable (fun z : ℝ => z ^ 3) volume c 1 :=
    (continuous_pow 3).intervalIntegrable _ _
  have hsec2 : (∫ z in c..1, (z - z ^ 3)) = ((1 ^ 2 - c ^ 2) / 2) - (1 - c ^ 4) / 4 := by
    rw [intervalIntegral.integral_sub hid_int hpow_int]
    rw [integral_id, hpow2]
  rw [hpow1, hsec2]
  have hc4 : c ^ 4 = 1 / 4 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hcsq]
      _ = 1 / 4 := by norm_num
  rw [hc4, hcsq]
  norm_num

private lemma integral_D7_one :
    (∫ _ in D7, (1 : ℝ)) =
      Real.pi * (2 * (1 / 3 - 1 / (3 * Real.sqrt 2))) := by
  calc
    (∫ _ in D7, (1 : ℝ)) =
        ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator (fun _ => (1 : ℝ)) (z, xy)) :=
      integral_D7_eq_iterated (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) measurable_const
        (fun q _ => by simp)
    _ = ∫ z : ℝ, innerVol7 z := by rfl
    _ = ∫ z : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
          (fun z : ℝ => Real.pi * min (z ^ 2) (1 - z ^ 2)) z := by
      rw [innerVol7_indicator]
    _ = ∫ z in Set.Ioc (0 : ℝ) 1, Real.pi * min (z ^ 2) (1 - z ^ 2) := by
      rw [integral_indicator measurableSet_Ioc]
    _ = ∫ z in (0 : ℝ)..1, Real.pi * min (z ^ 2) (1 - z ^ 2) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = Real.pi * ∫ z in (0 : ℝ)..1, min (z ^ 2) (1 - z ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.pi * (2 * (1 / 3 - 1 / (3 * Real.sqrt 2))) := by
      rw [min_integral]

private lemma integral_D7_z :
    (∫ q in D7, q.1) = Real.pi / 8 := by
  have hcont : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
  have hbd : ∀ q, q ∈ D7 → |q.1| ≤ 1 := by
    intro q hq
    have hbox := D7_subset_box hq
    have h1 := hbox.1
    rw [Set.mem_Icc] at h1
    exact abs_le.mpr ⟨by linarith, h1.2⟩
  calc
    (∫ q in D7, q.1) =
        ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) :=
      integral_D7_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.1) hcont.measurable hbd
    _ = ∫ z : ℝ, z * innerVol7 z := by
      congr 1
      funext z
      have hEqFun : (fun xy : ℝ × ℝ =>
          D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
          fun xy : ℝ × ℝ => z * D7.indicator (fun _ => (1 : ℝ)) (z, xy) := by
        funext xy
        by_cases h : (z, xy) ∈ D7
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          simp
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [hEqFun, MeasureTheory.integral_const_mul]
      rfl
    _ = ∫ z : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
          (fun z : ℝ => z * (Real.pi * min (z ^ 2) (1 - z ^ 2))) z := by
      congr 1
      funext z
      rw [innerVol7_indicator]
      by_cases hIoc : z ∈ Set.Ioc (0 : ℝ) 1
      · simp [Set.indicator, hIoc]
      · simp [Set.indicator, hIoc]
    _ = ∫ z in Set.Ioc (0 : ℝ) 1, z * (Real.pi * min (z ^ 2) (1 - z ^ 2)) := by
      rw [integral_indicator measurableSet_Ioc]
    _ = ∫ z in (0 : ℝ)..1, z * (Real.pi * min (z ^ 2) (1 - z ^ 2)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ z in (0 : ℝ)..1, Real.pi * (z * min (z ^ 2) (1 - z ^ 2)) := by
      congr 1
      funext z
      ring
    _ = Real.pi * ∫ z in (0 : ℝ)..1, z * min (z ^ 2) (1 - z ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.pi / 8 := by
      rw [z_min_integral]
      ring

private lemma integral_D7_x :
    (∫ q in D7, q.2.1) = 0 := by
  have hcont : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 := by fun_prop
  have hbd : ∀ q, q ∈ D7 → |q.2.1| ≤ 1 := by
    intro q hq
    have hbox := D7_subset_box hq
    exact abs_le.mpr (by simpa [Set.mem_Icc] using hbox.2.1)
  calc
    (∫ q in D7, q.2.1) =
        ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1) (z, xy)) :=
      integral_D7_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.2.1) hcont.measurable hbd
    _ = ∫ z : ℝ, 0 := by
      congr 1
      funext z
      by_cases hIoo : z ∈ Set.Ioo (0 : ℝ) 1
      · have hmin_nonneg : 0 ≤ min (z ^ 2) (1 - z ^ 2) := by
          apply le_min_iff.mpr
          constructor
          · positivity
          · have h1 : 1 - z > 0 := by linarith [hIoo.2]
            have h2 : 1 + z > 0 := by linarith [hIoo.1]
            nlinarith [mul_pos h1 h2]
        let R : ℝ := Real.sqrt (min (z ^ 2) (1 - z ^ 2))
        have hR : 0 ≤ R := Real.sqrt_nonneg _
        have hR2 : R ^ 2 = min (z ^ 2) (1 - z ^ 2) := Real.sq_sqrt hmin_nonneg
        have hfun : (fun xy : ℝ × ℝ =>
            D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1) (z, xy)) =
            (slice7 z).indicator (fun xy : ℝ × ℝ => xy.1) := by
          funext xy
          by_cases h : (z, xy) ∈ D7
          · have h' : xy ∈ slice7 z := h
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : xy ∉ slice7 z := h
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
        rw [hfun, integral_indicator (slice7_measurable z)]
        have hset : slice7 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
          rw [slice7_eq_ball z hIoo, hR2]
        rw [hset, disk_coord1_zero R hR]
      · have hsub := slice7_subset_singleton hIoo
        have hzero_fun : (fun xy : ℝ × ℝ =>
            D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.1) (z, xy)) = 0 := by
          funext xy
          by_cases h : (z, xy) ∈ D7
          · have hmem : xy ∈ slice7 z := h
            have hxy := hsub hmem
            have hxy0 : xy = (0 : ℝ × ℝ) := by simpa using hxy
            rw [Set.indicator_of_mem h, hxy0]
            rfl
          · rw [Set.indicator_of_notMem h]
            rfl
        rw [hzero_fun]
        simp
    _ = 0 := by simp

private lemma integral_D7_y :
    (∫ q in D7, q.2.2) = 0 := by
  have hcont : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.2 := by fun_prop
  have hbd : ∀ q, q ∈ D7 → |q.2.2| ≤ 1 := by
    intro q hq
    have hbox := D7_subset_box hq
    exact abs_le.mpr (by simpa [Set.mem_Icc] using hbox.2.2)
  calc
    (∫ q in D7, q.2.2) =
        ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2) (z, xy)) :=
      integral_D7_eq_iterated (fun q : ℝ × (ℝ × ℝ) => q.2.2) hcont.measurable hbd
    _ = ∫ z : ℝ, 0 := by
      congr 1
      funext z
      by_cases hIoo : z ∈ Set.Ioo (0 : ℝ) 1
      · have hmin_nonneg : 0 ≤ min (z ^ 2) (1 - z ^ 2) := by
          apply le_min_iff.mpr
          constructor
          · positivity
          · have h1 : 1 - z > 0 := by linarith [hIoo.2]
            have h2 : 1 + z > 0 := by linarith [hIoo.1]
            nlinarith [mul_pos h1 h2]
        let R : ℝ := Real.sqrt (min (z ^ 2) (1 - z ^ 2))
        have hR : 0 ≤ R := Real.sqrt_nonneg _
        have hR2 : R ^ 2 = min (z ^ 2) (1 - z ^ 2) := Real.sq_sqrt hmin_nonneg
        have hfun : (fun xy : ℝ × ℝ =>
            D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2) (z, xy)) =
            (slice7 z).indicator (fun xy : ℝ × ℝ => xy.2) := by
          funext xy
          by_cases h : (z, xy) ∈ D7
          · have h' : xy ∈ slice7 z := h
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : xy ∉ slice7 z := h
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
        rw [hfun, integral_indicator (slice7_measurable z)]
        have hset : slice7 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
          rw [slice7_eq_ball z hIoo, hR2]
        rw [hset, disk_coord2_zero R hR]
      · have hsub := slice7_subset_singleton hIoo
        have hzero_fun : (fun xy : ℝ × ℝ =>
            D7.indicator (fun q : ℝ × (ℝ × ℝ) => q.2.2) (z, xy)) = 0 := by
          funext xy
          by_cases h : (z, xy) ∈ D7
          · have hmem : xy ∈ slice7 z := h
            have hxy := hsub hmem
            have hxy0 : xy = (0 : ℝ × ℝ) := by simpa using hxy
            rw [Set.indicator_of_mem h, hxy0]
            rfl
          · rw [Set.indicator_of_notMem h]
            rfl
        rw [hzero_fun]
        simp
    _ = 0 := by simp

private lemma setIntegral_region7_eq (F : (Fin 3 → ℝ) → ℝ) (G : ℝ × (ℝ × ℝ) → ℝ)
    (hFG : ∀ p, F p = G (E3 p)) :
    (∫ p in region7, F p) = ∫ q in D7, G q := by
  have hmeas : MeasurableSet region7 := by
    rw [← preimage_D7]
    exact D7_measurable.preimage E3.measurable
  have h := E3_mp.setIntegral_preimage_emb E3.measurableEmbedding G D7
  rw [preimage_D7] at h
  rw [← h]
  refine setIntegral_congr_fun hmeas ?_
  intro p _
  exact hFG p

private lemma volume7_value :
    volume7 = Real.pi * (2 * (1 / 3 - 1 / (3 * Real.sqrt 2))) := by
  unfold volume7
  exact (setIntegral_region7_eq (fun _ : Fin 3 → ℝ => (1 : ℝ))
    (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (fun _ => rfl)).trans integral_D7_one

private lemma moment7_0_value : moment7 0 = 0 := by
  unfold moment7
  exact (setIntegral_region7_eq (fun p : Fin 3 → ℝ => p 0)
    (fun q : ℝ × (ℝ × ℝ) => q.2.1)
    (fun p => (E3_apply_2_1 p).symm)).trans integral_D7_x

private lemma moment7_1_value : moment7 1 = 0 := by
  unfold moment7
  exact (setIntegral_region7_eq (fun p : Fin 3 → ℝ => p 1)
    (fun q : ℝ × (ℝ × ℝ) => q.2.2)
    (fun p => (E3_apply_2_2 p).symm)).trans integral_D7_y

private lemma moment7_2_value : moment7 2 = Real.pi / 8 := by
  unfold moment7
  exact (setIntegral_region7_eq (fun p : Fin 3 → ℝ => p 2)
    (fun q : ℝ × (ℝ × ℝ) => q.1)
    (fun p => (E3_apply_1 p).symm)).trans integral_D7_z

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hle : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)
  refine lt_of_le_of_ne hle ?_
  intro h
  rw [← h] at hsq
  norm_num at hsq

private lemma volume_value_pos :
    0 < Real.pi * (2 * (1 / 3 - 1 / (3 * Real.sqrt 2))) := by
  have hs : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  have hlt : (1 : ℝ) / (3 * Real.sqrt 2) < 1 / 3 := by
    have hden : (0 : ℝ) < 3 := by norm_num
    have hden2 : (0 : ℝ) < 3 * Real.sqrt 2 := by positivity
    rw [div_lt_div_iff₀ hden2 hden]
    nlinarith [hs]
  have hdiff : 0 < 1 / 3 - 1 / (3 * Real.sqrt 2) := sub_pos.mpr hlt
  exact mul_pos Real.pi_pos (mul_pos two_pos hdiff)

private lemma centroid_ratio_value :
    (Real.pi / 8) / (Real.pi * (2 * (1 / 3 - 1 / (3 * Real.sqrt 2)))) =
      3 * (2 + Real.sqrt 2) / 16 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs1 : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  have hs1ne : Real.sqrt 2 - 1 ≠ 0 := by linarith
  have hMeq : 2 * ((1 / 3 : ℝ) - 1 / (3 * Real.sqrt 2)) =
      2 * (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) := by
    field_simp [hsne]
  rw [hMeq]
  field_simp [hpine, hsne, hs1ne]
  nlinarith [hsq]

theorem p7 : p7_stmt := by
  unfold p7_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [volume7_value]
    exact volume_value_pos
  · unfold centroid7
    rw [moment7_0_value]
    simp
  · unfold centroid7
    rw [moment7_1_value]
    simp
  · unfold centroid7
    rw [moment7_2_value, volume7_value]
    exact centroid_ratio_value

end

end awesome_exams.ma127.final.y2022_spring.p7
