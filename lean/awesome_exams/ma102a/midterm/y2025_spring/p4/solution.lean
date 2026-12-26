module

public import awesome_exams.ma102a.midterm.y2025_spring.p4.statement

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p4

@[expose] public section

open Filter
open scoped Topology ContDiff

private noncomputable def phi4 (v : ℝ × ℝ) : ℝ :=
  v.1 ^ 2 + v.2 + Real.sin (v.2 * v.1)

private noncomputable def L2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_phi4 : HasFDerivAt phi4 L2 (0, 0) := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) L2 (0, 0) := hasFDerivAt_snd
  have hmul : HasFDerivAt (fun v : ℝ × ℝ => v.2 * v.1)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).mul
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ)))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp
  have h3 : HasFDerivAt (fun v : ℝ × ℝ => Real.sin (v.2 * v.1))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hs := (Real.hasDerivAt_sin (0 * 0)).hasFDerivAt.comp (0, 0) hmul
    refine hs.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp [ContinuousLinearMap.toSpanSingleton]
  have hsum := (h1.add h2).add h3
  have hfun : ((fun v : ℝ × ℝ => v.1 ^ 2) + (fun v : ℝ × ℝ => v.2)) +
      (fun v : ℝ × ℝ => Real.sin (v.2 * v.1)) = phi4 := rfl
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  simp [L2]

private lemma contDiffAt_phi4 : ContDiffAt ℝ 1 phi4 (0, 0) := by
  unfold phi4
  fun_prop

set_option linter.dupNamespace false in
theorem p4 : p4_stmt := by
  have hfd : fderiv ℝ phi4 (0, 0) = L2 := hasFDerivAt_phi4.fderiv
  have hinr : L2 ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hinl : L2 ∘L ContinuousLinearMap.inl ℝ ℝ ℝ = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [L2]
  have if₂ : (fderiv ℝ phi4 (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hfd, hinr]
    exact ContinuousLinearMap.isInvertible_equiv
  set cdf := contDiffAt_phi4
  have pn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  set g := cdf.implicitFunction pn if₂
  refine ⟨g, ?_⟩
  have hg0 : g 0 = 0 := cdf.implicitFunction_apply_self pn if₂
  have h0 : phi4 (0, 0) = 0 := by norm_num [phi4]
  have heq0 := cdf.eventually_apply_implicitFunction pn if₂
  have heq : ∀ᶠ y in 𝓝 (0 : ℝ), F (g y, y) = 0 := by
    filter_upwards [heq0] with y hy
    rw [h0] at hy
    exact hy
  have hcd : ContDiffAt ℝ 1 g 0 := cdf.contDiffAt_implicitFunction pn if₂
  have hevd : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ g y := by
    have he := hcd.eventually (by simp : (1 : ℕ∞ω) ≠ ∞)
    exact he.mono (fun y hy => hy.differentiableAt_one)
  have hstrict := cdf.hasStrictFDerivAt_implicitFunction pn if₂
  have hder : (-(fderiv ℝ phi4 (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      (fderiv ℝ phi4 (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ 0 := by
    rw [hfd, hinl]
    simp
  rw [hder] at hstrict
  have hderiv0 : HasDerivAt g 0 0 :=
    (hasStrictDerivAt_iff_hasStrictFDerivAt.mpr hstrict).hasDerivAt
  have hcomb : ∀ᶠ y in 𝓝 (0 : ℝ), F (g y, y) = 0 ∧ DifferentiableAt ℝ g y :=
    heq.and hevd
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp hcomb
  refine ⟨δ, hδpos, hg0, ?_, ?_, hderiv0⟩
  · intro y hy
    rw [Set.mem_Ioo] at hy
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr hy
    exact (hball hd).1
  · intro y hy
    rw [Set.mem_Ioo] at hy
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr hy
    exact (hball hd).2.differentiableWithinAt

end

end awesome_exams.ma102a.midterm.y2025_spring.p4
