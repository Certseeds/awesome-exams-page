module

public import awesome_exams.ma127.final.y2020_spring_2.p9.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p9

open MeasureTheory Set
open scoped Interval

public section

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

private noncomputable def e3z : P3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

private noncomputable def E3z : P3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  e3z.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)

private lemma E3z_apply_1 (p : P3) : (E3z p).1 = p 2 := by
  rfl

private lemma E3z_apply_2_1 (p : P3) : (E3z p).2.1 = p 0 := by
  change (Fin.removeNth 2 p) 0 = p 0
  rw [Fin.removeNth_apply]
  have h0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [h0]

private lemma E3z_apply_2_2 (p : P3) : (E3z p).2.2 = p 1 := by
  change (Fin.removeNth 2 p) 1 = p 1
  rw [Fin.removeNth_apply]
  have h1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  rw [h1]

private lemma E3z_mp : MeasurePreserving E3z (volume : Measure P3) volume := by
  have h3 : MeasurePreserving e3z (volume : Measure P3)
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
  exact hprod.comp h3

private def D9 : Set (ℝ × (ℝ × ℝ)) :=
  {q : ℝ × (ℝ × ℝ) |
    0 ≤ q.1 ∧
      q.1 ≤ Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) ∧
      q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 16}

private def Disk9 : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ 16}

private lemma preimage_D9 : E3z ⁻¹' D9 = region9 := by
  ext p
  simp only [Set.mem_preimage, D9, region9, Set.mem_ofPred_eq]
  rw [E3z_apply_1 p, E3z_apply_2_1 p, E3z_apply_2_2 p]

private lemma D9_closed : IsClosed D9 := by
  have h1 : IsClosed {q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.1} :=
    isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {q : ℝ × (ℝ × ℝ) |
      q.1 ≤ Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2))} := by
    have hrhs : Continuous fun q : ℝ × (ℝ × ℝ) =>
        Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) := by fun_prop
    exact isClosed_le continuous_fst hrhs
  have h3 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 16} := by
    have hlhs : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
    exact isClosed_le hlhs continuous_const
  have hD : D9 =
      {q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.1} ∩
      ({q : ℝ × (ℝ × ℝ) | q.1 ≤ Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2))} ∩
       {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 16}) := by
    ext q
    simp [D9]
  rw [hD]
  exact h1.inter (h2.inter h3)

private lemma D9_measurable : MeasurableSet D9 := D9_closed.measurableSet

private lemma Disk9_measurable : MeasurableSet Disk9 := by
  have hcont : Continuous fun xy : ℝ × ℝ => xy.1 ^ 2 + xy.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma D9_compact : IsCompact D9 := by
  let box : Set (ℝ × (ℝ × ℝ)) :=
    Icc (0 : ℝ) 2 ×ˢ (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4)
  have hbox : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine IsCompact.of_isClosed_subset hbox D9_closed ?_
  intro q hq
  rcases hq with ⟨hz0, hz1, hr⟩
  have hsq1 : Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ 4 := by
    calc Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)
        ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hsq2 : Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) ≤ 2 := by
    calc Real.sqrt (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2))
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hx2 : q.2.1 ^ 2 ≤ 16 := by nlinarith [sq_nonneg q.2.2]
  have hy2 : q.2.2 ^ 2 ≤ 16 := by nlinarith [sq_nonneg q.2.1]
  refine ⟨⟨hz0, hz1.trans hsq2⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> nlinarith

private lemma integral_D9_fubini (g : ℝ × (ℝ × ℝ) → ℝ) (hg : Continuous g) :
    (∫ q in D9, g q) =
      ∫ xy : ℝ × ℝ, ∫ z : ℝ, D9.indicator g (z, xy) := by
  have hIntOn : IntegrableOn g D9 (volume : Measure (ℝ × (ℝ × ℝ))) :=
    hg.continuousOn.integrableOn_compact D9_compact
  have hIntF : Integrable (D9.indicator g) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff D9_measurable).mpr hIntOn
  have hIntProd :
      Integrable (D9.indicator g)
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntF
  rw [(integral_indicator D9_measurable).symm, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  exact MeasureTheory.integral_prod_symm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (f := D9.indicator g) hIntProd

private lemma integral_D9_xy (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ q in D9, f q.2) =
      ∫ xy in Disk9, Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) * f xy := by
  have hg : Continuous (fun q : ℝ × (ℝ × ℝ) => f q.2) := hf.comp continuous_snd
  rw [integral_D9_fubini (fun q => f q.2) hg]
  have hinner : ∀ xy : ℝ × ℝ,
      (∫ z : ℝ, D9.indicator (fun q : ℝ × (ℝ × ℝ) => f q.2) (z, xy)) =
        Disk9.indicator
          (fun xy : ℝ × ℝ => Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) * f xy) xy := by
    intro xy
    by_cases hxy : xy ∈ Disk9
    · have hfun : (fun z : ℝ => D9.indicator (fun q : ℝ × (ℝ × ℝ) => f q.2) (z, xy)) =
          (Icc (0 : ℝ) (Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)))).indicator
            (fun _ => f xy) := by
        funext z
        by_cases hz : z ∈ Icc (0 : ℝ) (Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)))
        · have hmem : (z, xy) ∈ D9 := ⟨hz.1, hz.2, hxy⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
        · have hmem : (z, xy) ∉ D9 := fun h => hz ⟨h.1, h.2.1⟩
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc, sub_zero, max_eq_left (Real.sqrt_nonneg _),
        Set.indicator_of_mem hxy]
    · have hfun : (fun z : ℝ => D9.indicator (fun q : ℝ × (ℝ × ℝ) => f q.2) (z, xy)) =
          fun _ => 0 := by
        funext z
        have hmem : (z, xy) ∉ D9 := fun h => hxy h.2.2
        simp [Set.indicator_of_notMem hmem]
      rw [hfun, integral_zero, Set.indicator_of_notMem hxy]
  simp_rw [hinner]
  exact integral_indicator Disk9_measurable

private lemma integral_D9_z :
    (∫ q in D9, q.1) =
      ∫ xy in Disk9, Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) / 2 := by
  rw [integral_D9_fubini (fun q => q.1) continuous_fst]
  have hinner : ∀ xy : ℝ × ℝ,
      (∫ z : ℝ, D9.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
        Disk9.indicator
          (fun xy : ℝ × ℝ => Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) / 2) xy := by
    intro xy
    by_cases hxy : xy ∈ Disk9
    · let h : ℝ := Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2))
      have hh0 : 0 ≤ h := Real.sqrt_nonneg _
      have hfun : (fun z : ℝ => D9.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
          (Icc (0 : ℝ) h).indicator (fun z : ℝ => z) := by
        funext z
        by_cases hz : z ∈ Icc (0 : ℝ) h
        · have hmem : (z, xy) ∈ D9 := ⟨hz.1, hz.2, hxy⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
        · have hmem : (z, xy) ∉ D9 := fun hq => hz ⟨hq.1, hq.2.1⟩
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      rw [hfun, integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hh0, integral_id,
        Set.indicator_of_mem hxy]
      have hsq : h ^ 2 = Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [hsq]
      ring
    · have hfun : (fun z : ℝ => D9.indicator (fun q : ℝ × (ℝ × ℝ) => q.1) (z, xy)) =
          fun _ => 0 := by
        funext z
        have hmem : (z, xy) ∉ D9 := fun h => hxy h.2.2
        simp [Set.indicator_of_notMem hmem]
      rw [hfun, integral_zero, Set.indicator_of_notMem hxy]
  simp_rw [hinner]
  exact integral_indicator Disk9_measurable

private lemma disk9_polar (F : ℝ × ℝ → ℝ) (fr fθ : ℝ → ℝ)
    (hF : ∀ r θ : ℝ, 0 < r → r ≤ 4 →
      r * F (r * Real.cos θ, r * Real.sin θ) = fr r * fθ θ) :
    (∫ xy in Disk9, F xy) =
      (∫ r in (0 : ℝ)..4, fr r) * (∫ θ in (-Real.pi)..Real.pi, fθ θ) := by
  rw [(integral_indicator Disk9_measurable).symm]
  rw [(integral_comp_polarCoord_symm (Disk9.indicator F)).symm]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • Disk9.indicator F (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ 4 then fr p.1 else 0) * fθ p.2)
      polarCoord.target := by
    intro p hp
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ Disk9 ↔ p.1 ≤ 4 := by
      dsimp [Disk9]
      rw [hnorm]
      constructor
      · intro h
        nlinarith [sq_nonneg (p.1 - 4), hrpos, h]
      · intro h
        nlinarith [hrpos]
    by_cases hle : p.1 ≤ 4
    · have hmem : polarCoord.symm p ∈ Disk9 := hmemS.mpr hle
      change p.1 • Disk9.indicator F (polarCoord.symm p) =
        (if p.1 ≤ 4 then fr p.1 else 0) * fθ p.2
      rw [Set.indicator_of_mem hmem, smul_eq_mul, polarCoord_symm_apply]
      simp only [hle, ↓reduceIte]
      exact hF p.1 p.2 hrpos hle
    · have hnot : polarCoord.symm p ∉ Disk9 := fun h => hle (hmemS.mp h)
      change p.1 • Disk9.indicator F (polarCoord.symm p) =
        (if p.1 ≤ 4 then fr p.1 else 0) * fθ p.2
      rw [Set.indicator_of_notMem hnot, smul_eq_mul]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq, polarCoord_target]
  rw [Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => if r ≤ 4 then fr r else 0) fθ (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  congr 1
  · have hind : (fun r : ℝ => if r ≤ 4 then fr r else 0) = (Iic (4 : ℝ)).indicator fr := by
      funext r
      by_cases h : r ≤ 4 <;> simp [Set.indicator, h]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic 4 = Ioc (0 : ℝ) 4 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma integral_r_sqrt :
    (∫ r in (0 : ℝ)..4, r * Real.sqrt r) = 64 / 5 := by
  have hcongr : (∫ r in (0 : ℝ)..4, r * Real.sqrt r) =
      ∫ r in (0 : ℝ)..4, r ^ (3 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    change r * Real.sqrt r = r ^ (3 / 2 : ℝ)
    have hr0 : 0 ≤ r := by
      simp at hr
      linarith [hr.1]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr0]
    · norm_num
    · norm_num
  rw [hcongr, integral_rpow (a := 0) (b := 4) (r := (3 / 2 : ℝ)) (by left; norm_num)]
  norm_num

private lemma volume9_eq : volume9 = 128 * Real.pi / 5 := by
  unfold volume9
  have hpre : (∫ _p in region9, (1 : ℝ)) = ∫ _q in D9, (1 : ℝ) := by
    have h := E3z_mp.setIntegral_preimage_emb E3z.measurableEmbedding
      (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) D9
    rw [preimage_D9] at h
    exact h
  rw [hpre, integral_D9_xy (fun _ => (1 : ℝ)) continuous_const]
  rw [disk9_polar (fun xy => Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) * 1)
    (fun r => r * Real.sqrt r) (fun _ => (1 : ℝ))]
  · rw [integral_r_sqrt, intervalIntegral.integral_const]
    simp
    ring
  · intro r θ hr _
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq, Real.sqrt_sq hr.le]
    ring

private lemma momentX9_eq : momentX9 = 0 := by
  unfold momentX9
  have hpre : (∫ p in region9, p 0) = ∫ q in D9, q.2.1 := by
    have hcongr : (∫ p in region9, p 0) = ∫ p in region9, (E3z p).2.1 := by
      have hmeas : MeasurableSet region9 := by
        rw [← preimage_D9]
        exact D9_measurable.preimage E3z.measurable
      apply setIntegral_congr_fun hmeas
      intro p _
      exact (E3z_apply_2_1 p).symm
    rw [hcongr]
    have h := E3z_mp.setIntegral_preimage_emb E3z.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => q.2.1) D9
    rw [preimage_D9] at h
    exact h
  rw [hpre, integral_D9_xy (fun xy : ℝ × ℝ => xy.1) continuous_fst]
  rw [disk9_polar (fun xy => Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) * xy.1)
    (fun r => r ^ 2 * Real.sqrt r) Real.cos]
  · rw [integral_cos]
    simp
  · intro r θ hr _
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq, Real.sqrt_sq hr.le]
    ring

private lemma momentY9_eq : momentY9 = 0 := by
  unfold momentY9
  have hpre : (∫ p in region9, p 1) = ∫ q in D9, q.2.2 := by
    have hcongr : (∫ p in region9, p 1) = ∫ p in region9, (E3z p).2.2 := by
      have hmeas : MeasurableSet region9 := by
        rw [← preimage_D9]
        exact D9_measurable.preimage E3z.measurable
      apply setIntegral_congr_fun hmeas
      intro p _
      exact (E3z_apply_2_2 p).symm
    rw [hcongr]
    have h := E3z_mp.setIntegral_preimage_emb E3z.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => q.2.2) D9
    rw [preimage_D9] at h
    exact h
  rw [hpre, integral_D9_xy (fun xy : ℝ × ℝ => xy.2) continuous_snd]
  rw [disk9_polar (fun xy => Real.sqrt (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) * xy.2)
    (fun r => r ^ 2 * Real.sqrt r) Real.sin]
  · rw [integral_sin]
    simp
  · intro r θ hr _
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq, Real.sqrt_sq hr.le]
    ring

private lemma momentZ9_eq : momentZ9 = 64 * Real.pi / 3 := by
  unfold momentZ9
  have hpre : (∫ p in region9, p 2) = ∫ q in D9, q.1 := by
    have hcongr : (∫ p in region9, p 2) = ∫ p in region9, (E3z p).1 := by
      have hmeas : MeasurableSet region9 := by
        rw [← preimage_D9]
        exact D9_measurable.preimage E3z.measurable
      apply setIntegral_congr_fun hmeas
      intro p _
      exact (E3z_apply_1 p).symm
    rw [hcongr]
    have h := E3z_mp.setIntegral_preimage_emb E3z.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => q.1) D9
    rw [preimage_D9] at h
    exact h
  rw [hpre, integral_D9_z]
  rw [disk9_polar (fun xy => Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) / 2)
    (fun r => r ^ 2 / 2) (fun _ => (1 : ℝ))]
  · rw [intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
    simp
    ring
  · intro r θ hr _
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq, Real.sqrt_sq hr.le]
    ring

theorem p9 : p9_stmt := by
  unfold p9_stmt centroid9
  rw [volume9_eq, momentX9_eq, momentY9_eq, momentZ9_eq]
  constructor
  · positivity
  · have hz : (64 * Real.pi / 3) / (128 * Real.pi / 5) = (5 : ℝ) / 6 := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hz]
    simp

end

end awesome_exams.ma127.final.y2020_spring_2.p9
