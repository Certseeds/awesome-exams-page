module

public import awesome_exams.ma127.final.y2022_spring.p6.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p6

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma integrable_indicator_Ioc_pow (R : ℝ) (k : ℕ) :
    Integrable (fun r : ℝ => (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k) r)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hIcc : IntegrableOn (fun r : ℝ => r ^ k) (Set.Icc (0 : ℝ) R) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc (continuous_pow k).continuousOn
  have hIoc : IntegrableOn (fun r : ℝ => r ^ k) (Set.Ioc (0 : ℝ) R) volume :=
    hIcc.mono_set (fun r hr => ⟨hr.1.le, hr.2⟩)
  have hglob : Integrable ((Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hIoc
  exact hglob.mono_measure Measure.restrict_le_self

private lemma theta_cont_integrable (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ)
    (hb : ∀ θ, |g θ| ≤ C) :
    Integrable g (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    hg.measurable.aestronglyMeasurable
  refine Integrable.of_bound hmeas C ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs]
  exact hb θ

private lemma integral_fpow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (∫ r : ℝ, (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k) r
      ∂(volume.restrict (Set.Ioi (0 : ℝ)))) = R ^ (k + 1) / (k + 1 : ℝ) := by
  rw [show (∫ r : ℝ, (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k) r
      ∂(volume.restrict (Set.Ioi (0 : ℝ)))) =
      ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k) r
        from by rfl]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) R = Set.Ioc (0 : ℝ) R := by
    ext r; simp [Set.mem_Ioi, Set.mem_Ioc]
  rw [hinter, ← intervalIntegral.integral_of_le hR]
  rw [integral_pow]
  have h0 : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
  rw [h0, sub_zero]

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

private lemma theta_cos_sin_zero :
    (∫ θ : ℝ, Real.cos θ * Real.sin θ
      ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi) ≤ Real.pi)]
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sin x * Real.sin x)
        (Real.cos x * Real.sin x) x := by
    intro x _
    have h1 := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    convert h2 using 1
    · funext y
      rw [Pi.mul_apply]
      ring
    · ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos x * Real.sin x)
      volume (-Real.pi) Real.pi := by
    have hcont : Continuous fun x : ℝ => Real.cos x * Real.sin x := by fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma disk_poly_integral (R : ℝ) (hR : 0 ≤ R) :
    (∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2},
      (1 + q.1) * (1 + q.2)) = Real.pi * R ^ 2 := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  let g : ℝ × ℝ → ℝ := fun q => (1 + q.1) * (1 + q.2)
  have hSmeas : MeasurableSet S := by
    have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  have hstep1 : (∫ q in S, g q) = ∫ q : ℝ × ℝ, S.indicator g q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, g q) = Real.pi * R ^ 2
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator g q) =
      ∫ p in polarCoord.target, p.1 • S.indicator g (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator g)).symm
  rw [hstep2]
  let f1 : ℝ → ℝ := fun r => (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ 1) r
  let f2 : ℝ → ℝ := fun r => (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ 2) r
  let f3 : ℝ → ℝ := fun r => (Set.Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ 3) r
  let g1 : ℝ → ℝ := fun _ => (1 : ℝ)
  let g2 : ℝ → ℝ := fun θ => Real.cos θ
  let g3 : ℝ → ℝ := fun θ => Real.sin θ
  let g4 : ℝ → ℝ := fun θ => Real.cos θ * Real.sin θ
  let H1 : ℝ × ℝ → ℝ := fun p => f1 p.1 * g1 p.2
  let H2 : ℝ × ℝ → ℝ := fun p => f2 p.1 * g2 p.2
  let H3 : ℝ × ℝ → ℝ := fun p => f2 p.1 * g3 p.2
  let H4 : ℝ × ℝ → ℝ := fun p => f3 p.1 * g4 p.2
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator g (polarCoord.symm p))
      (fun p : ℝ × ℝ => H1 p + H2 p + H3 p + H4 p)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator g (polarCoord.symm p) = H1 p + H2 p + H3 p + H4 p
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ R := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h
        nlinarith [sq_nonneg (p.1 - R), hrpos, h, hR]
      · intro h
        nlinarith [mul_le_mul_of_nonneg_left h hrpos.le, hR]
    have hx : (polarCoord.symm p).1 = p.1 * Real.cos p.2 := by rw [polarCoord_symm_apply]
    have hy : (polarCoord.symm p).2 = p.1 * Real.sin p.2 := by rw [polarCoord_symm_apply]
    have hgval : g (polarCoord.symm p) =
        (1 + p.1 * Real.cos p.2) * (1 + p.1 * Real.sin p.2) := by
      dsimp [g]
      rw [hx, hy]
    by_cases hle : p.1 ≤ R
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      have hmemic : p.1 ∈ Set.Ioc (0 : ℝ) R := ⟨hrpos, hle⟩
      have hf1v : f1 p.1 = p.1 := by
        dsimp [f1]; rw [Set.indicator_of_mem hmemic]; simp
      have hf2v : f2 p.1 = p.1 ^ 2 := by
        dsimp [f2]; rw [Set.indicator_of_mem hmemic]
      have hf3v : f3 p.1 = p.1 ^ 3 := by
        dsimp [f3]; rw [Set.indicator_of_mem hmemic]
      rw [Set.indicator_of_mem hmem, hgval]
      simp only [H1, H2, H3, H4, g1, g2, g3, g4, hf1v, hf2v, hf3v, mul_one]
      ring
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      have hnotic : p.1 ∉ Set.Ioc (0 : ℝ) R := by intro h; exact hle h.2
      have hf1v : f1 p.1 = 0 := by
        dsimp [f1]; rw [Set.indicator_of_notMem hnotic]
      have hf2v : f2 p.1 = 0 := by
        dsimp [f2]; rw [Set.indicator_of_notMem hnotic]
      have hf3v : f3 p.1 = 0 := by
        dsimp [f3]; rw [Set.indicator_of_notMem hnotic]
      rw [Set.indicator_of_notMem hnot]
      simp only [H1, H2, H3, H4, hf1v, hf2v, hf3v, smul_zero, zero_mul, add_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  let μr : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μθ : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  have hmeasure_eq : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = μr.prod μθ := by
    rw [polarCoord_target, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hf1 : Integrable f1 μr := by
    dsimp [f1]
    exact integrable_indicator_Ioc_pow R 1
  have hf2 : Integrable f2 μr := by
    dsimp [f2]
    exact integrable_indicator_Ioc_pow R 2
  have hf3 : Integrable f3 μr := by
    dsimp [f3]
    exact integrable_indicator_Ioc_pow R 3
  have hg1 : Integrable g1 μθ := by
    change Integrable (fun _ : ℝ => (1 : ℝ)) μθ
    exact integrable_const 1
  have hg2 : Integrable g2 μθ :=
    theta_cont_integrable Real.cos Real.continuous_cos 1 (fun θ => Real.abs_cos_le_one θ)
  have hg3 : Integrable g3 μθ := by
    refine theta_cont_integrable Real.sin Real.continuous_sin 1 ?_
    intro θ
    simpa [g3] using Real.abs_sin_le_one θ
  have hg4 : Integrable g4 μθ := by
    refine theta_cont_integrable g4 (by fun_prop) 1 ?_
    intro θ
    dsimp [g4]
    rw [abs_mul]
    have hc := Real.abs_cos_le_one θ
    have hs := Real.abs_sin_le_one θ
    nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ), hc, hs]
  have hi1 : Integrable H1 (volume.restrict polarCoord.target) := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = μr.prod μθ from hmeasure_eq]
    exact Integrable.mul_prod hf1 hg1
  have hi2 : Integrable H2 (volume.restrict polarCoord.target) := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = μr.prod μθ from hmeasure_eq]
    exact Integrable.mul_prod hf2 hg2
  have hi3 : Integrable H3 (volume.restrict polarCoord.target) := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = μr.prod μθ from hmeasure_eq]
    exact Integrable.mul_prod hf2 hg3
  have hi4 : Integrable H4 (volume.restrict polarCoord.target) := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = μr.prod μθ from hmeasure_eq]
    exact Integrable.mul_prod hf3 hg4
  let μ : Measure (ℝ × ℝ) := volume.restrict polarCoord.target
  change (∫ p : ℝ × ℝ, H1 p + H2 p + H3 p + H4 p ∂μ) = Real.pi * R ^ 2
  have hi12 : Integrable (fun p : ℝ × ℝ => H1 p + H2 p) μ := hi1.add hi2
  have hi34 : Integrable (fun p : ℝ × ℝ => H3 p + H4 p) μ := hi3.add hi4
  rw [show (fun p : ℝ × ℝ => H1 p + H2 p + H3 p + H4 p) =
      fun p => (H1 p + H2 p) + (H3 p + H4 p) from by funext p; ring]
  rw [MeasureTheory.integral_add hi12 hi34, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_add hi3 hi4]
  have hI1 : (∫ p : ℝ × ℝ, H1 p ∂μ) = (R ^ 2 / 2) * (2 * Real.pi) := by
    rw [show μ = μr.prod μθ from hmeasure_eq]
    rw [MeasureTheory.integral_prod_mul (μ := μr) (ν := μθ) (f := f1) (g := g1)]
    have hr1 : (∫ r : ℝ, f1 r ∂μr) = R ^ 2 / 2 := by
      have h := integral_fpow R hR 1
      dsimp [f1, μr] at h ⊢
      convert h using 1
      norm_num
    have ht1 : (∫ θ : ℝ, g1 θ ∂μθ) = 2 * Real.pi := by
      dsimp [g1, μθ]
      exact theta_one
    rw [hr1, ht1]
  have hI2 : (∫ p : ℝ × ℝ, H2 p ∂μ) = 0 := by
    rw [show μ = μr.prod μθ from hmeasure_eq]
    rw [MeasureTheory.integral_prod_mul (μ := μr) (ν := μθ) (f := f2) (g := g2)]
    have ht2 : (∫ θ : ℝ, g2 θ ∂μθ) = 0 := by
      dsimp [g2, μθ]
      exact theta_cos_zero
    rw [ht2, mul_zero]
  have hI3 : (∫ p : ℝ × ℝ, H3 p ∂μ) = 0 := by
    rw [show μ = μr.prod μθ from hmeasure_eq]
    rw [MeasureTheory.integral_prod_mul (μ := μr) (ν := μθ) (f := f2) (g := g3)]
    have ht3 : (∫ θ : ℝ, g3 θ ∂μθ) = 0 := by
      dsimp [g3, μθ]
      exact theta_sin_zero
    rw [ht3, mul_zero]
  have hI4 : (∫ p : ℝ × ℝ, H4 p ∂μ) = 0 := by
    rw [show μ = μr.prod μθ from hmeasure_eq]
    rw [MeasureTheory.integral_prod_mul (μ := μr) (ν := μθ) (f := f3) (g := g4)]
    have ht4 : (∫ θ : ℝ, g4 θ ∂μθ) = 0 := by
      dsimp [g4, μθ]
      exact theta_cos_sin_zero
    rw [ht4, mul_zero]
  rw [hI1, hI2, hI3, hI4]
  ring

theorem p6 : p6_stmt := by
  unfold p6_stmt integral6 region6
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  let R : ℝ := Real.sqrt 2
  let diskR : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2}
  have hR : 0 ≤ R := Real.sqrt_nonneg 2
  have hR2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpre : e ⁻¹' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 * q.1 + 2 * q.2} =
      {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ 2 * p 0 + 2 * p 1} := by
    ext p
    simp [e, MeasurableEquiv.finTwoArrow_apply]
  rw [← hpre]
  have hfun : (fun p : Fin 2 → ℝ => p 0 * p 1) =
      fun p : Fin 2 → ℝ =>
        (MeasurableEquiv.finTwoArrow (α := ℝ) p).1 *
          (MeasurableEquiv.finTwoArrow (α := ℝ) p).2 := by
    funext p
    simp [MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  have hpre_eq := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
    (fun q : ℝ × ℝ => q.1 * q.2)
    {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 * q.1 + 2 * q.2}
  rw [show (∫ p in (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 * q.1 + 2 * q.2},
        (MeasurableEquiv.finTwoArrow (α := ℝ) p).1 *
          (MeasurableEquiv.finTwoArrow (α := ℝ) p).2) =
      ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 * q.1 + 2 * q.2}, q.1 * q.2
        from hpre_eq]
  have hdiskmeas : MeasurableSet diskR := by
    have hcont : Continuous fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2 := by fun_prop
    dsimp [diskR]
    exact measurableSet_le hcont.measurable measurable_const
  have hfunT : Set.EqOn (fun u : ℝ × ℝ => (u + ((1 : ℝ), (1 : ℝ))).1 *
        (u + ((1 : ℝ), (1 : ℝ))).2)
      (fun u : ℝ × ℝ => (1 + u.1) * (1 + u.2)) diskR := by
    intro u _
    change (u.1 + 1) * (u.2 + 1) = (1 + u.1) * (1 + u.2)
    ring
  have himage : (fun u : ℝ × ℝ => u + ((1 : ℝ), (1 : ℝ))) '' diskR =
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 * q.1 + 2 * q.2} := by
    dsimp [diskR]
    rw [show R ^ 2 = 2 from hR2]
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      dsimp at hu ⊢
      nlinarith [hu]
    · intro hq
      refine ⟨(q.1 - 1, q.2 - 1), ?_, ?_⟩
      · dsimp at hq ⊢
        nlinarith [hq]
      · ext <;> simp
  have hmpT : MeasurePreserving (fun u : ℝ × ℝ => u + ((1 : ℝ), (1 : ℝ)))
      (volume : Measure (ℝ × ℝ)) volume :=
    MeasureTheory.measurePreserving_add_right (volume : Measure (ℝ × ℝ)) ((1 : ℝ), (1 : ℝ))
  have hEmbT : MeasurableEmbedding (fun u : ℝ × ℝ => u + ((1 : ℝ), (1 : ℝ))) :=
    (MeasurableEquiv.addRight ((1 : ℝ), (1 : ℝ))).measurableEmbedding
  have htrans := hmpT.setIntegral_image_emb hEmbT
    (fun q : ℝ × ℝ => q.1 * q.2) diskR
  rw [← himage, htrans]
  rw [setIntegral_congr_fun hdiskmeas hfunT]
  rw [disk_poly_integral R hR, hR2]
  ring

end

end awesome_exams.ma127.final.y2022_spring.p6
