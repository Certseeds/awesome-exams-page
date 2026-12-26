module

public import awesome_exams.ma117.final.y2023_fall.p1_3.statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p1_3

open Filter
open scoped Topology

public section

private lemma p1_3_exists :
    ∃ y : ℝ → ℝ,
      y 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), rel1_3 x (y x)) ∧
      HasDerivAt y (-1) 0 := by
  let F : ℝ × ℝ → ℝ := fun p =>
    Real.exp (p.1 - p.2) + p.1 * (p.1 + 2 * p.2) - p.1 - Real.sin p.1 - 1
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, F p)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, -p.1 - p.2)
      map_add' := fun p q => Prod.ext rfl (by simp; ring)
      map_smul' := fun r p => Prod.ext rfl (by simp; ring)
      invFun := fun p => (p.1, -p.1 - p.2)
      left_inv := fun p => Prod.ext rfl (by simp)
      right_inv := fun p => Prod.ext rfl (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfst : HasStrictFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := hasStrictFDerivAt_snd
  have hexp : HasStrictFDerivAt (fun p : ℝ × ℝ => Real.exp (p.1 - p.2))
      ((Real.exp ((0 : ℝ) - 0)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
    have h := (Real.hasStrictDerivAt_exp ((0 : ℝ) - 0)).comp_hasStrictFDerivAt
      (0, 0) (hfst.sub hsnd)
    simpa [Function.comp_def] using h
  have hprod : HasStrictFDerivAt (fun p : ℝ × ℝ => p.1 * (p.1 + 2 * p.2))
      ((0 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        ((0 : ℝ) + 2 * (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    hfst.mul (hfst.add (hsnd.const_mul 2))
  have hsin : HasStrictFDerivAt (fun p : ℝ × ℝ => Real.sin p.1)
      ((Real.cos 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have h := (Real.hasStrictDerivAt_sin 0).comp_hasStrictFDerivAt (0, 0) hfst
    simpa [Function.comp_def] using h
  have hF : HasStrictFDerivAt F
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have h := (((hexp.add hprod).sub hfst).sub hsin).sub (hasStrictFDerivAt_const (1 : ℝ) (0, 0))
    convert h using 1
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    simp
    ring
  have hG : HasStrictFDerivAt G (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have h := hfst.prodMk hF
    convert h using 1
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    ext <;> simp [L]
  have hG0 : G (0, 0) = (0, 0) := by
    ext <;> simp [G, F]
  let H := hG.localInverse G L (0, 0)
  let y : ℝ → ℝ := fun x => (H (x, 0)).2
  have hH0 : H (0, 0) = (0, 0) := by
    have h := hG.localInverse_apply_image
    rwa [hG0] at h
  have hy0 : y 0 = 0 := by
    simp [y, hH0]
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), G (H q) = q := by
    have h := hG.eventually_right_inverse
    rwa [hG0] at h
  have htend : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hyev : ∀ᶠ x in 𝓝 (0 : ℝ), rel1_3 x (y x) := by
    filter_upwards [htend.eventually hright] with x hx
    have h1 : (H (x, 0)).1 = x := congrArg Prod.fst hx
    have h2 : F (H (x, 0)) = 0 := congrArg Prod.snd hx
    have hHpair : H (x, 0) = (x, y x) := Prod.ext h1 rfl
    rw [hHpair] at h2
    change Real.exp (x - y x) + x * (x + 2 * y x) = x + Real.sin x + 1
    dsimp [F] at h2
    linarith
  have hH_deriv : HasStrictFDerivAt H (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have h := hG.to_localInverse
    rwa [hG0] at h
  have hinc : HasStrictFDerivAt (fun x : ℝ => (x, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) (0 : ℝ) :=
    (hasStrictFDerivAt_id (0 : ℝ)).prodMk (hasStrictFDerivAt_const (0 : ℝ) (0 : ℝ))
  have hcomp : HasStrictFDerivAt (fun x : ℝ => H (x, (0 : ℝ)))
      ((L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (0 : ℝ) :=
    HasStrictFDerivAt.comp (f := fun x : ℝ => (x, (0 : ℝ))) (0 : ℝ) hH_deriv hinc
  have hy_fderiv : HasStrictFDerivAt y
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) (0 : ℝ) :=
    HasStrictFDerivAt.comp (f := fun x : ℝ => H (x, (0 : ℝ))) (0 : ℝ)
      (hasStrictFDerivAt_snd (p := H (0, 0))) hcomp
  have hy_deriv : HasDerivAt y (-1) 0 := by
    have h := hy_fderiv.hasFDerivAt.hasDerivAt
    convert h using 1
    change (-1 : ℝ) = -(1 : ℝ) - 0
    norm_num
  exact ⟨y, hy0, hyev, hy_deriv⟩

theorem p1_3 : p1_3_stmt := by
  refine ⟨p1_3_exists, ?_⟩
  intro y dy hy0 hyev hyd
  let F : ℝ → ℝ := fun x => Real.exp (x - y x) + x * (x + 2 * y x) - x - Real.sin x - 1
  have hdiff_inner : HasDerivAt (fun x : ℝ => x - y x) (1 - dy) (0 : ℝ) := by
    have h := (hasDerivAt_id' (0 : ℝ)).sub hyd
    convert h using 1
  have h_exp : HasDerivAt (fun x : ℝ => Real.exp (x - y x))
      (Real.exp ((0 : ℝ) - y 0) * (1 - dy)) (0 : ℝ) := by
    have h := (Real.hasDerivAt_exp ((0 : ℝ) - y 0)).comp (0 : ℝ) hdiff_inner
    simpa [Function.comp_def] using h
  have h_lin : HasDerivAt (fun x : ℝ => x + 2 * y x) (1 + 2 * dy) (0 : ℝ) := by
    have h := (hasDerivAt_id' (0 : ℝ)).add (hyd.const_mul 2)
    convert h using 1
  have h_prod : HasDerivAt (fun x : ℝ => x * (x + 2 * y x))
      ((1 : ℝ) * ((0 : ℝ) + 2 * y 0) + (0 : ℝ) * (1 + 2 * dy)) (0 : ℝ) := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul h_lin
    convert h using 1
  have hsum : HasDerivAt (fun x : ℝ => Real.exp (x - y x) + x * (x + 2 * y x))
      (Real.exp ((0 : ℝ) - y 0) * (1 - dy) +
        ((1 : ℝ) * ((0 : ℝ) + 2 * y 0) + (0 : ℝ) * (1 + 2 * dy))) (0 : ℝ) := by
    have h := h_exp.add h_prod
    convert h using 1
  have hx : HasDerivAt (fun x : ℝ => x) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin x) 1 (0 : ℝ) := by
    simpa using Real.hasDerivAt_sin (0 : ℝ)
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (0 : ℝ) :=
    hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hF : HasDerivAt F
      (Real.exp ((0 : ℝ) - y 0) * (1 - dy) +
        ((1 : ℝ) * ((0 : ℝ) + 2 * y 0) + (0 : ℝ) * (1 + 2 * dy)) - 1 - 1 - 0)
      (0 : ℝ) := by
    have h1 := hsum.sub hx
    have h2 := h1.sub hsin
    have h3 := h2.sub hconst
    convert h3 using 1
  have hevF : F =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [hyev] with x hx
    change Real.exp (x - y x) + x * (x + 2 * y x) - x - Real.sin x - 1 = 0
    rw [hx]
    ring
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (Real.exp ((0 : ℝ) - y 0) * (1 - dy) +
        ((1 : ℝ) * ((0 : ℝ) + 2 * y 0) + (0 : ℝ) * (1 + 2 * dy)) - 1 - 1 - 0)
      (0 : ℝ) := by
    exact hF.congr_of_eventuallyEq hevF.symm
  have hun : (Real.exp ((0 : ℝ) - y 0) * (1 - dy) +
        ((1 : ℝ) * ((0 : ℝ) + 2 * y 0) + (0 : ℝ) * (1 + 2 * dy)) - 1 - 1 - 0) = 0 :=
    hzero.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [hy0] at hun
  norm_num at hun
  linarith

end

end awesome_exams.ma117.final.y2023_fall.p1_3
