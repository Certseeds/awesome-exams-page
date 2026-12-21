module

public import awesome_exams.ma127.final.y2025_spring.p1_5.statement
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p1_5

open Filter
open scoped Topology

public section

private lemma smulRight_continuous :
    Continuous (fun c : ℝ => ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) c) := by
  have h := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous
  have hfun : ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) :
      ℝ → (ℝ →L[ℝ] ℝ)) =
      fun c : ℝ => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c := by
    funext c
    exact ContinuousLinearMap.smulRightL_apply_apply ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) c
  rwa [hfun] at h

private lemma optionA_imp1 :
    ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      partialsContinuous15 f p → DifferentiableAt ℝ f p := by
  intro f p hpc
  rcases hpc with ⟨hpExist, hevExist, hcontX, hcontY⟩
  let f₁ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun x y =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (partialXFun15 f (x, y))
  let f₂ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun x y =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (partialYFun15 f (x, y))
  have hdf₁ : ∀ᶠ v in 𝓝 p,
      HasFDerivAt (fun x : ℝ => f (x, v.2)) (Function.uncurry f₁ v) v.1 := by
    filter_upwards [hevExist] with v hv
    rcases hv with ⟨hvx, hvy⟩
    have hL : fderiv ℝ (fun x : ℝ => f (x, v.2)) v.1 = Function.uncurry f₁ v := by
      apply ContinuousLinearMap.ext_ring
      simp [partialXFun15, f₁, Function.uncurry,
        ContinuousLinearMap.smulRight_apply]
    have h := hvx.hasFDerivAt
    rwa [hL] at h
  have hdf₂ : ∀ᶠ v in 𝓝 p,
      HasFDerivAt (fun y : ℝ => f (v.1, y)) (Function.uncurry f₂ v) v.2 := by
    filter_upwards [hevExist] with v hv
    rcases hv with ⟨hvx, hvy⟩
    have hL : fderiv ℝ (fun y : ℝ => f (v.1, y)) v.2 = Function.uncurry f₂ v := by
      apply ContinuousLinearMap.ext_ring
      simp [partialYFun15, f₂, Function.uncurry,
        ContinuousLinearMap.smulRight_apply]
    have h := hvy.hasFDerivAt
    rwa [hL] at h
  have hcf₁ : ContinuousAt (Function.uncurry f₁) p := by
    have h := smulRight_continuous.continuousAt.comp hcontX
    have hfun : Function.uncurry f₁ = fun v : ℝ × ℝ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (partialXFun15 f v) := by
      funext v
      rfl
    rw [hfun]
    exact h
  have hcf₂ : ContinuousAt (Function.uncurry f₂) p := by
    have h := smulRight_continuous.continuousAt.comp hcontY
    have hfun : Function.uncurry f₂ = fun v : ℝ × ℝ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (partialYFun15 f v) := by
      funext v
      rfl
    rw [hfun]
    exact h
  have hmain := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun x y : ℝ => f (x, y)) (f₁ := f₁) (f₂ := f₂) hdf₁ hdf₂ hcf₁ hcf₂
  have hfuneq : (↿(fun x y : ℝ => f (x, y))) = f := by
    funext q
    rfl
  have hdiff : DifferentiableAt ℝ (↿(fun x y : ℝ => f (x, y))) p :=
    hmain.hasFDerivAt.differentiableAt
  rwa [hfuneq] at hdiff

private noncomputable def gB (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

private noncomputable def fB (p : ℝ × ℝ) : ℝ := gB p.1

private lemma hasDerivAt_gB_zero : HasDerivAt gB 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ • (gB (0 + t) - gB 0)‖ ≤ ‖t‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := by simpa using ht
    have hg0 : gB 0 = 0 := by simp [gB]
    have hgt : gB t = t ^ 2 * Real.sin (1 / t) := by simp [gB, ht']
    have hval : t⁻¹ • (gB (0 + t) - gB 0) = t * Real.sin (1 / t) := by
      rw [zero_add, hg0, sub_zero, hgt, smul_eq_mul]
      field_simp [ht']
    rw [hval, norm_mul]
    simp only [Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1 / t)) (abs_nonneg t)
  have hlim : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (continuous_norm.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    simpa using h
  exact squeeze_zero_norm' hbound hlim

private lemma hasDerivAt_gB_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt gB (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := by
    simpa using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t⁻¹)) (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹)) x :=
    (Real.hasDerivAt_sin (x⁻¹)).comp x hinv
  have hprod := hsq.fun_mul hsin
  have hmain : HasDerivAt (fun t : ℝ => t ^ 2 * Real.sin (t⁻¹))
      (2 * x * Real.sin (x⁻¹) + x ^ 2 * (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹))) x := hprod
  have hconv : HasDerivAt (fun t : ℝ => t ^ 2 * Real.sin (t⁻¹))
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    refine hmain.congr_deriv ?_
    field_simp [hx]
    ring
  have heq : gB =ᶠ[𝓝 x] fun t : ℝ => t ^ 2 * Real.sin (t⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [gB, ht]
  exact hconv.congr_of_eventuallyEq heq

private lemma partialXFun15_fB (x : ℝ) : partialXFun15 fB (x, (0 : ℝ)) = deriv gB x := by
  unfold partialXFun15
  change deriv (fun t : ℝ => fB (t, (0 : ℝ))) x = deriv gB x
  have hfun : (fun t : ℝ => fB (t, (0 : ℝ))) = gB := by
    funext t
    rfl
  rw [hfun]

private lemma diff_fB_zero : DifferentiableAt ℝ fB ((0 : ℝ), (0 : ℝ)) := by
  have hg := hasDerivAt_gB_zero.differentiableAt
  have hfst : DifferentiableAt ℝ Prod.fst ((0 : ℝ), (0 : ℝ)) := differentiableAt_fst
  have hcomp := hg.comp ((0 : ℝ), (0 : ℝ)) hfst
  have hfun : gB ∘ Prod.fst = fB := by
    funext p
    rfl
  rwa [hfun] at hcomp

private noncomputable def xSeq15 (n : ℕ) : ℝ :=
  1 / (2 * Real.pi * ((n : ℝ) + 1))

private lemma xSeq15_ne_zero (n : ℕ) : xSeq15 n ≠ 0 := by
  unfold xSeq15
  have hden : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
  positivity

private lemma xSeq15_recip (n : ℕ) :
    1 / xSeq15 n = 2 * Real.pi * ((n : ℝ) + 1) := by
  unfold xSeq15
  have hden : 2 * Real.pi * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne : (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ≠ 0 := xSeq15_ne_zero n
  field_simp [hne, hden]

private lemma deriv_gB_seq (n : ℕ) : deriv gB (xSeq15 n) = -1 := by
  have h := hasDerivAt_gB_ne (xSeq15_ne_zero n)
  rw [h.deriv]
  have hnat : 2 * Real.pi * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  have hsin0 : Real.sin (1 / xSeq15 n) = 0 := by
    rw [xSeq15_recip n, hnat]
    simpa using Real.sin_add_nat_mul_two_pi (0 : ℝ) (n + 1)
  have hcos0 : Real.cos (1 / xSeq15 n) = 1 := by
    rw [xSeq15_recip n, hnat]
    simpa using Real.cos_add_nat_mul_two_pi (0 : ℝ) (n + 1)
  rw [hsin0, hcos0]
  ring

private lemma xSeq15_tendsto : Tendsto xSeq15 atTop (𝓝 (0 : ℝ)) := by
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmul := hbase.const_mul (1 / (2 * Real.pi))
  have hfun : xSeq15 = fun n : ℕ => (1 / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := by
    funext n
    unfold xSeq15
    field_simp [Real.pi_pos.ne']
  rw [hfun]
  simpa using hmul

private lemma partialXFun15_fB_zero :
    partialXFun15 fB ((0 : ℝ), (0 : ℝ)) = 0 := by
  rw [partialXFun15_fB]
  exact hasDerivAt_gB_zero.deriv

private lemma not_cont_partialX_fB :
    ¬ ContinuousAt (partialXFun15 fB) ((0 : ℝ), (0 : ℝ)) := by
  intro hcont
  let q : ℕ → ℝ × ℝ := fun n => (xSeq15 n, (0 : ℝ))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h := xSeq15_tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [q] using h
  have htend := hcont.tendsto.comp hq
  have hconst : (fun n : ℕ => partialXFun15 fB (q n)) = fun _ => (-1 : ℝ) := by
    funext n
    dsimp [q]
    rw [partialXFun15_fB, deriv_gB_seq n]
  have hval0 : partialXFun15 fB ((0 : ℝ), (0 : ℝ)) = 0 := partialXFun15_fB_zero
  change Tendsto (fun n : ℕ => partialXFun15 fB (q n)) atTop
    (𝓝 (partialXFun15 fB ((0 : ℝ), (0 : ℝ)))) at htend
  rw [hconst, hval0] at htend
  have huniq := tendsto_nhds_unique htend (tendsto_const_nhds (x := (-1 : ℝ)))
  norm_num at huniq

private lemma not_partialsContinuous_fB :
    ¬ partialsContinuous15 fB ((0 : ℝ), (0 : ℝ)) := by
  intro hpc
  exact not_cont_partialX_fB hpc.2.2.1

private noncomputable def fC15 (p : ℝ × ℝ) : ℝ :=
  2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

private lemma fC15_partialsExist :
    partialsExist15 fC15 ((0 : ℝ), (0 : ℝ)) := by
  constructor
  · unfold partialXExists15
    change DifferentiableAt ℝ (fun x : ℝ => fC15 (x, (0 : ℝ))) (0 : ℝ)
    have hfun : (fun x : ℝ => fC15 (x, (0 : ℝ))) = fun _ => 0 := by
      funext x
      simp [fC15]
    rw [hfun]
    exact differentiableAt_const 0
  · unfold partialYExists15
    change DifferentiableAt ℝ (fun y : ℝ => fC15 ((0 : ℝ), y)) (0 : ℝ)
    have hfun : (fun y : ℝ => fC15 ((0 : ℝ), y)) = fun _ => 0 := by
      funext y
      simp [fC15]
    rw [hfun]
    exact differentiableAt_const 0

private lemma fC15_zero : fC15 ((0 : ℝ), (0 : ℝ)) = 0 := by
  simp [fC15]

private lemma not_cont_fC15 :
    ¬ ContinuousAt fC15 ((0 : ℝ), (0 : ℝ)) := by
  intro hcont
  let d : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdne : ∀ n, d n ≠ 0 := by
    intro n; dsimp [d]; positivity
  have hq : Tendsto (fun n : ℕ => (d n, d n)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h := hd.prodMk_nhds hd
    simpa using h
  have htend := hcont.tendsto.comp hq
  have hconst : (fun n : ℕ => fC15 (d n, d n)) = fun _ => (1 : ℝ) := by
    funext n
    unfold fC15
    have hn := hdne n
    field_simp [hn]
    ring
  have hval0 := fC15_zero
  change Tendsto (fun n : ℕ => fC15 (d n, d n)) atTop
    (𝓝 (fC15 ((0 : ℝ), (0 : ℝ)))) at htend
  rw [hconst, hval0] at htend
  have huniq := tendsto_nhds_unique htend (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at huniq

private noncomputable def fD15 (p : ℝ × ℝ) : ℝ := |p.1|

private lemma cont_fD15 : ContinuousAt fD15 ((0 : ℝ), (0 : ℝ)) := by
  unfold fD15
  exact (continuous_abs.comp continuous_fst).continuousAt

private lemma not_partialsExist_fD15 :
    ¬ partialsExist15 fD15 ((0 : ℝ), (0 : ℝ)) := by
  intro h
  have hx : partialXExists15 fD15 ((0 : ℝ), (0 : ℝ)) := h.1
  unfold partialXExists15 at hx
  change DifferentiableAt ℝ (fun x : ℝ => fD15 (x, (0 : ℝ))) (0 : ℝ) at hx
  have hfun : (fun x : ℝ => fD15 (x, (0 : ℝ))) = (abs : ℝ → ℝ) := by
    funext x
    rfl
  rw [hfun] at hx
  exact not_differentiableAt_abs_zero hx

private lemma optionA15 : OptionA15 := by
  constructor
  · intro f p hpc
    exact optionA_imp1 f p hpc
  · intro f p hd
    exact hd.continuousAt

private lemma not_optionB15 : ¬ OptionB15 := by
  intro hB
  have hpc : partialsContinuous15 fB ((0 : ℝ), (0 : ℝ)) :=
    hB.1 fB ((0 : ℝ), (0 : ℝ)) diff_fB_zero
  exact not_partialsContinuous_fB hpc

private lemma not_optionC15 : ¬ OptionC15 := by
  intro hC
  exact not_cont_fC15 (hC.2 fC15 ((0 : ℝ), (0 : ℝ)) fC15_partialsExist)

private lemma not_optionD15 : ¬ OptionD15 := by
  intro hD
  exact not_partialsExist_fD15 (hD.2 fD15 ((0 : ℝ), (0 : ℝ)) cont_fD15)

theorem p1_5 : p1_5_stmt := ⟨optionA15, not_optionB15, not_optionC15, not_optionD15⟩

end

end awesome_exams.ma127.final.y2025_spring.p1_5
