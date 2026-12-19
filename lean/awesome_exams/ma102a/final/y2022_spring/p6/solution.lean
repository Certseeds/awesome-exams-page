module

public import awesome_exams.ma102a.final.y2022_spring.p6.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p6

open MeasureTheory
open scoped Topology Interval

public section

/-! # 第 6 题解答 -/

private lemma deriv_mul_const' (c x : ℝ) :
    deriv (fun s : ℝ => s * c) x = c := by
  have h : HasDerivAt (fun s : ℝ => s * c) (1 * c) x := by
    simpa [id_eq] using (hasDerivAt_id x).mul_const c
  rw [h.deriv]
  ring

private lemma deriv_const_mul_cos (c x : ℝ) :
    deriv (fun t : ℝ => c * Real.cos t) x = c * (-Real.sin x) := by
  rw [(Real.hasDerivAt_cos x).const_mul c |>.deriv]

private lemma deriv_const_mul_sin (c x : ℝ) :
    deriv (fun t : ℝ => c * Real.sin t) x = c * Real.cos x := by
  rw [(Real.hasDerivAt_sin x).const_mul c |>.deriv]

private lemma deriv_const_fun (c x : ℝ) :
    deriv (fun _ : ℝ => c) x = 0 := by
  rw [(hasDerivAt_const x c).deriv]

private lemma conePartialR6_eq (r θ : ℝ) :
    conePartialR6 r θ = (Real.cos θ, Real.sin θ, 1) := by
  dsimp [conePartialR6]
  have h1 : deriv (fun s : ℝ => (conePatch6 s θ).1) r = Real.cos θ := by
    have hfun : (fun s : ℝ => (conePatch6 s θ).1) =
        fun s : ℝ => s * Real.cos θ := by
      ext s; simp [conePatch6]
    rw [hfun]
    exact deriv_mul_const' (Real.cos θ) r
  have h2 : deriv (fun s : ℝ => (conePatch6 s θ).2.1) r = Real.sin θ := by
    have hfun : (fun s : ℝ => (conePatch6 s θ).2.1) =
        fun s : ℝ => s * Real.sin θ := by
      ext s; simp [conePatch6]
    rw [hfun]
    exact deriv_mul_const' (Real.sin θ) r
  have h3 : deriv (fun s : ℝ => (conePatch6 s θ).2.2) r = 1 := by
    have hfun : (fun s : ℝ => (conePatch6 s θ).2.2) = id := by
      ext s; simp [conePatch6]
    rw [hfun]
    exact (hasDerivAt_id r).deriv
  rw [h1, h2, h3]

private lemma conePartialTheta6_eq (r θ : ℝ) :
    conePartialTheta6 r θ = (-r * Real.sin θ, r * Real.cos θ, 0) := by
  dsimp [conePartialTheta6]
  have h1 : deriv (fun t : ℝ => (conePatch6 r t).1) θ =
      -r * Real.sin θ := by
    have hfun : (fun t : ℝ => (conePatch6 r t).1) =
        fun t : ℝ => r * Real.cos t := by
      ext t; simp [conePatch6]
    rw [hfun, deriv_const_mul_cos]
    ring
  have h2 : deriv (fun t : ℝ => (conePatch6 r t).2.1) θ =
      r * Real.cos θ := by
    have hfun : (fun t : ℝ => (conePatch6 r t).2.1) =
        fun t : ℝ => r * Real.sin t := by
      ext t; simp [conePatch6]
    rw [hfun]
    exact deriv_const_mul_sin r θ
  have h3 : deriv (fun t : ℝ => (conePatch6 r t).2.2) θ = 0 := by
    have hfun : (fun t : ℝ => (conePatch6 r t).2.2) = fun _ : ℝ => r := by
      ext t; simp [conePatch6]
    rw [hfun]
    exact deriv_const_fun r θ
  rw [h1, h2, h3]

theorem coneNormal6_eq (r θ : ℝ) :
    coneNormal6 r θ = (r * Real.cos θ, r * Real.sin θ, -r) := by
  unfold coneNormal6 cross3
  rw [conePartialTheta6_eq, conePartialR6_eq]
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · have htrig := Real.sin_sq_add_cos_sq θ
      linear_combination (-r) * htrig

private lemma diskPartialR6_eq (r θ : ℝ) :
    diskPartialR6 r θ = (Real.cos θ, Real.sin θ, 0) := by
  dsimp [diskPartialR6]
  have h1 : deriv (fun s : ℝ => (diskPatch6 s θ).1) r = Real.cos θ := by
    have hfun : (fun s : ℝ => (diskPatch6 s θ).1) =
        fun s : ℝ => s * Real.cos θ := by
      ext s; simp [diskPatch6]
    rw [hfun]
    exact deriv_mul_const' (Real.cos θ) r
  have h2 : deriv (fun s : ℝ => (diskPatch6 s θ).2.1) r = Real.sin θ := by
    have hfun : (fun s : ℝ => (diskPatch6 s θ).2.1) =
        fun s : ℝ => s * Real.sin θ := by
      ext s; simp [diskPatch6]
    rw [hfun]
    exact deriv_mul_const' (Real.sin θ) r
  have h3 : deriv (fun s : ℝ => (diskPatch6 s θ).2.2) r = 0 := by
    have hfun : (fun s : ℝ => (diskPatch6 s θ).2.2) = fun _ : ℝ => (1 : ℝ) := by
      ext s; simp [diskPatch6]
    rw [hfun]
    exact deriv_const_fun 1 r
  rw [h1, h2, h3]

private lemma diskPartialTheta6_eq (r θ : ℝ) :
    diskPartialTheta6 r θ = (-r * Real.sin θ, r * Real.cos θ, 0) := by
  dsimp [diskPartialTheta6]
  have h1 : deriv (fun t : ℝ => (diskPatch6 r t).1) θ =
      -r * Real.sin θ := by
    have hfun : (fun t : ℝ => (diskPatch6 r t).1) =
        fun t : ℝ => r * Real.cos t := by
      ext t; simp [diskPatch6]
    rw [hfun, deriv_const_mul_cos]
    ring
  have h2 : deriv (fun t : ℝ => (diskPatch6 r t).2.1) θ =
      r * Real.cos θ := by
    have hfun : (fun t : ℝ => (diskPatch6 r t).2.1) =
        fun t : ℝ => r * Real.sin t := by
      ext t; simp [diskPatch6]
    rw [hfun]
    exact deriv_const_mul_sin r θ
  have h3 : deriv (fun t : ℝ => (diskPatch6 r t).2.2) θ = 0 := by
    have hfun : (fun t : ℝ => (diskPatch6 r t).2.2) = fun _ : ℝ => (1 : ℝ) := by
      ext t; simp [diskPatch6]
    rw [hfun]
    exact deriv_const_fun 1 θ
  rw [h1, h2, h3]

theorem diskNormal6_eq (r θ : ℝ) :
    diskNormal6 r θ = (0, 0, r) := by
  unfold diskNormal6 cross3
  rw [diskPartialR6_eq, diskPartialTheta6_eq]
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · have htrig := Real.sin_sq_add_cos_sq θ
      linear_combination r * htrig

private lemma r3_integral : (∫ r in (0 : ℝ)..1, r ^ 3) = 1 / 4 := by
  rw [integral_pow]
  norm_num

private lemma r1_integral : (∫ r in (0 : ℝ)..1, r) = 1 / 2 := by
  rw [show (fun r : ℝ => r) = fun r : ℝ => r ^ 1 by ext; ring]
  rw [integral_pow]
  norm_num

lemma p6_proof : p6_stmt := by
  change flux6 = Real.pi / 2
  unfold flux6
  have hcone : ∀ r θ : ℝ,
      vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ) =
        (Real.cos θ ^ 3 + Real.sin θ ^ 3 - 1) * r ^ 3 := by
    intro r θ
    rw [coneNormal6_eq r θ]
    simp [vdot3, vecField6, conePatch6]
    ring
  have hdisk : ∀ r θ : ℝ,
      vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ) = r := by
    intro r θ
    rw [diskNormal6_eq r θ]
    simp [vdot3, vecField6, diskPatch6]
  have hinner_cone : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..1,
          vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ)) =
        (Real.cos θ ^ 3 + Real.sin θ ^ 3 - 1) / 4 := by
    intro θ
    rw [show (fun r : ℝ => vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ)) =
        fun r : ℝ => (Real.cos θ ^ 3 + Real.sin θ ^ 3 - 1) * r ^ 3 by
      ext r
      exact hcone r θ]
    rw [intervalIntegral.integral_const_mul, r3_integral]
    ring
  have hinner_disk : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..1,
          vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ)) = 1 / 2 := by
    intro θ
    rw [show (fun r : ℝ => vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ)) =
        fun r : ℝ => r by
      ext r
      exact hdisk r θ]
    exact r1_integral
  have houter_cone : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1, vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ)) =
      -Real.pi / 2 := by
    rw [show (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
        vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ)) =
        fun θ : ℝ => (Real.cos θ ^ 3 + Real.sin θ ^ 3 - 1) / 4 by
      ext θ; exact hinner_cone θ]
    have hfun : (fun θ : ℝ => (Real.cos θ ^ 3 + Real.sin θ ^ 3 - 1) / 4) =
        fun θ : ℝ => (1 / 4 : ℝ) * Real.cos θ ^ 3 +
          (1 / 4 : ℝ) * Real.sin θ ^ 3 - (1 / 4 : ℝ) * 1 := by
      ext θ; ring
    rw [hfun]
    have hc3 : Continuous fun θ : ℝ => Real.cos θ ^ 3 := by fun_prop
    have hs3 : Continuous fun θ : ℝ => Real.sin θ ^ 3 := by fun_prop
    have h1 : IntervalIntegrable
        (fun θ : ℝ => (1 / 4 : ℝ) * Real.cos θ ^ 3) volume (0 : ℝ) (2 * Real.pi) :=
      (continuous_const.mul hc3).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun θ : ℝ => (1 / 4 : ℝ) * Real.sin θ ^ 3) volume (0 : ℝ) (2 * Real.pi) :=
      (continuous_const.mul hs3).intervalIntegrable _ _
    have h3 : IntervalIntegrable
        (fun _ : ℝ => (1 / 4 : ℝ) * 1) volume (0 : ℝ) (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.add h2) h3]
    rw [intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    rw [integral_cos_pow_three, integral_sin_pow_three]
    simp [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    ring
  have houter_disk : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1, vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ)) =
      Real.pi := by
    rw [show (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
        vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ)) = fun _ : ℝ => (1 / 2 : ℝ) by
      ext θ; exact hinner_disk θ]
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [houter_cone, houter_disk]
  ring


theorem p6 : p6_stmt := p6_proof

end

end awesome_exams.ma102a.final.y2022_spring.p6
