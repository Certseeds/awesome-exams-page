module

public import awesome_exams.ma127.final.y2023_fall.p9.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory

namespace awesome_exams.ma127.final.y2023_fall.p9

open scoped Interval

public section

private lemma vecF9_apply_0 (p : P3) :
    vecF9 p 0 = Real.exp (p 1 + 2 * p 2) := by
  simp [vecF9]

private lemma vecF9_apply_1 (p : P3) :
    vecF9 p 1 = p 0 * Real.exp (p 1 + 2 * p 2) := by
  simp [vecF9]

private lemma vecF9_apply_2 (p : P3) :
    vecF9 p 2 = 2 * p 0 * Real.exp (p 1 + 2 * p 2) := by
  simp [vecF9]

private lemma partial9_phi9_0 (p : P3) :
    partial9 phi9 0 p = Real.exp (p 1 + 2 * p 2) := by
  unfold partial9 phi9
  have hfun : (fun t : ℝ => (Function.update p 0 (p 0 + t)) 0 *
      Real.exp ((Function.update p 0 (p 0 + t)) 1 +
        2 * (Function.update p 0 (p 0 + t)) 2)) =
      fun t : ℝ => (p 0 + t) * Real.exp (p 1 + 2 * p 2) := by
    funext t
    simp [Function.update]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hconst : HasDerivAt (fun _ : ℝ => Real.exp (p 1 + 2 * p 2)) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have h := hlin.mul hconst
  have hfun2 : (fun t : ℝ => (p 0 + t) * Real.exp (p 1 + 2 * p 2)) =
      (fun t : ℝ => p 0 + t) * (fun _ : ℝ => Real.exp (p 1 + 2 * p 2)) := by
    funext t
    simp
  rw [hfun2, h.deriv]
  simp

private lemma partial9_phi9_1 (p : P3) :
    partial9 phi9 1 p = p 0 * Real.exp (p 1 + 2 * p 2) := by
  unfold partial9 phi9
  have hfun : (fun t : ℝ => (Function.update p 1 (p 1 + t)) 0 *
      Real.exp ((Function.update p 1 (p 1 + t)) 1 +
        2 * (Function.update p 1 (p 1 + t)) 2)) =
      fun t : ℝ => p 0 * Real.exp ((p 1 + 2 * p 2) + t) := by
    funext t
    have hupd0 : (Function.update p 1 (p 1 + t)) 0 = p 0 := by simp [Function.update]
    have hupd1 : (Function.update p 1 (p 1 + t)) 1 = p 1 + t := by simp [Function.update]
    have hupd2 : (Function.update p 1 (p 1 + t)) 2 = p 2 := by simp [Function.update]
    rw [hupd0, hupd1, hupd2]
    rw [show p 1 + t + 2 * p 2 = p 1 + 2 * p 2 + t by ring]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => (p 1 + 2 * p 2) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1 + 2 * p 2)
  have hexp := hlin.exp
  have h := hexp.const_mul (p 0)
  rw [h.deriv]
  simp [show (p 1 + 2 * p 2) + (0 : ℝ) = p 1 + 2 * p 2 by ring]

private lemma partial9_phi9_2 (p : P3) :
    partial9 phi9 2 p = 2 * p 0 * Real.exp (p 1 + 2 * p 2) := by
  unfold partial9 phi9
  have hfun : (fun t : ℝ => (Function.update p 2 (p 2 + t)) 0 *
      Real.exp ((Function.update p 2 (p 2 + t)) 1 +
        2 * (Function.update p 2 (p 2 + t)) 2)) =
      fun t : ℝ => p 0 * Real.exp ((p 1 + 2 * p 2) + 2 * t) := by
    funext t
    have hupd0 : (Function.update p 2 (p 2 + t)) 0 = p 0 := by simp [Function.update]
    have hupd1 : (Function.update p 2 (p 2 + t)) 1 = p 1 := by simp [Function.update]
    have hupd2 : (Function.update p 2 (p 2 + t)) 2 = p 2 + t := by simp [Function.update]
    rw [hupd0, hupd1, hupd2]
    rw [show p 1 + 2 * (p 2 + t) = p 1 + 2 * p 2 + 2 * t by ring]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => (p 1 + 2 * p 2) + 2 * t) 2 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (p 1 + 2 * p 2)
    simpa using h
  have hexp := hlin.exp
  have h := hexp.const_mul (p 0)
  rw [h.deriv]
  have h0 : (p 1 + 2 * p 2) + 2 * (0 : ℝ) = p 1 + 2 * p 2 := by ring
  rw [h0]
  ring

private lemma isPotential9_phi9 : IsPotential9 phi9 := by
  intro i p
  fin_cases i
  · dsimp
    rw [partial9_phi9_0 p, vecF9_apply_0 p]
  · dsimp
    rw [partial9_phi9_1 p, vecF9_apply_1 p]
  · dsimp
    rw [partial9_phi9_2 p, vecF9_apply_2 p]

private lemma curve9_apply_0 (t : ℝ) :
    curve9 t 0 = Real.cos t + (2 / Real.sqrt 11) * Real.sin t := by
  simp [curve9]

private lemma curve9_apply_1 (t : ℝ) :
    curve9 t 1 = -Real.cos t + (1 / Real.sqrt 11) * Real.sin t := by
  simp [curve9]

private lemma curve9_apply_2 (t : ℝ) :
    curve9 t 2 = -(3 / Real.sqrt 11) * Real.sin t := by
  simp [curve9]

private lemma curve9_zero : curve9 0 = start9 := by
  funext i
  fin_cases i <;> simp [curve9, start9]

private lemma curve9_pi : curve9 Real.pi = end9 := by
  funext i
  fin_cases i <;> simp [curve9, end9, Real.cos_pi, Real.sin_pi]

private lemma curve9_ellipsoid (t : ℝ) :
    curve9 t 0 ^ 2 + 2 * curve9 t 1 ^ 2 + 3 * curve9 t 2 ^ 2 = 3 := by
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have hs : Real.sqrt 11 ≠ 0 := by positivity
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  rw [curve9_apply_0, curve9_apply_1, curve9_apply_2]
  field_simp [hs]
  ring_nf
  nlinarith [h11, htrig]

private lemma curve9_plane (t : ℝ) :
    curve9 t 0 + curve9 t 1 + curve9 t 2 = 0 := by
  rw [curve9_apply_0, curve9_apply_1, curve9_apply_2]
  ring

private lemma curve9_contDiff : ContDiff ℝ 1 curve9 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · dsimp
    have hfun : (fun t : ℝ => curve9 t 0) = fun t : ℝ =>
        Real.cos t + (2 / Real.sqrt 11) * Real.sin t := by
      funext t
      exact curve9_apply_0 t
    rw [hfun]
    fun_prop
  · dsimp
    have hfun : (fun t : ℝ => curve9 t 1) = fun t : ℝ =>
        -Real.cos t + (1 / Real.sqrt 11) * Real.sin t := by
      funext t
      exact curve9_apply_1 t
    rw [hfun]
    fun_prop
  · dsimp
    have hfun : (fun t : ℝ => curve9 t 2) = fun t : ℝ =>
        -(3 / Real.sqrt 11) * Real.sin t := by
      funext t
      exact curve9_apply_2 t
    rw [hfun]
    fun_prop

private lemma hasDerivAt_phi9_comp (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phi9 (γ s))
      (dot3 (vecF9 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) t := by
  have hγi : ∀ i : Fin 3, ContDiff ℝ 1 (fun s : ℝ => γ s i) := fun i =>
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hγ
  have hd : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => γ s i)
      (deriv (fun s : ℝ => γ s i) t) t := fun i =>
    ((hγi i).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => γ s 1 + 2 * γ s 2)
      (deriv (fun s : ℝ => γ s 1) t + 2 * deriv (fun s : ℝ => γ s 2) t) t :=
    (hd 1).add ((hd 2).const_mul 2)
  have hexp := hlin.exp
  have hprod := (hd 0).mul hexp
  have hPhi : HasDerivAt (fun s : ℝ => phi9 (γ s))
      (deriv (fun s : ℝ => γ s 0) t * Real.exp (γ t 1 + 2 * γ t 2) +
        γ t 0 * (Real.exp (γ t 1 + 2 * γ t 2) *
          (deriv (fun s : ℝ => γ s 1) t + 2 * deriv (fun s : ℝ => γ s 2) t))) t :=
    hprod
  have hval : deriv (fun s : ℝ => γ s 0) t * Real.exp (γ t 1 + 2 * γ t 2) +
        γ t 0 * (Real.exp (γ t 1 + 2 * γ t 2) *
          (deriv (fun s : ℝ => γ s 1) t + 2 * deriv (fun s : ℝ => γ s 2) t)) =
      dot3 (vecF9 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t) := by
    simp only [dot3, Fin.sum_univ_three]
    rw [vecF9_apply_0, vecF9_apply_1, vecF9_apply_2]
    ring
  exact hPhi.congr_deriv hval

private lemma integrand9_continuous (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => dot3 (vecF9 (γ t))
      (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) := by
  have hγi : ∀ i : Fin 3, ContDiff ℝ 1 (fun s : ℝ => γ s i) := fun i =>
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hγ
  have hc : ∀ i : Fin 3, Continuous (fun t : ℝ => γ t i) := fun i =>
    (hγi i).continuous
  have hd : ∀ i : Fin 3, Continuous
      (fun t : ℝ => deriv (fun s : ℝ => γ s i) t) := fun i =>
    (hγi i).continuous_deriv_one
  have hexp : Continuous fun t : ℝ => Real.exp (γ t 1 + 2 * γ t 2) :=
    Real.continuous_exp.comp ((hc 1).add ((hc 2).const_mul 2))
  have hterm1 : Continuous fun t : ℝ =>
      Real.exp (γ t 1 + 2 * γ t 2) * deriv (fun s : ℝ => γ s 0) t :=
    hexp.mul (hd 0)
  have hterm2 : Continuous fun t : ℝ =>
      (γ t 0 * Real.exp (γ t 1 + 2 * γ t 2)) *
        deriv (fun s : ℝ => γ s 1) t :=
    ((hc 0).mul hexp).mul (hd 1)
  have hterm3 : Continuous fun t : ℝ =>
      (2 * γ t 0 * Real.exp (γ t 1 + 2 * γ t 2)) *
        deriv (fun s : ℝ => γ s 2) t :=
    (((hc 0).const_mul 2).mul hexp).mul (hd 2)
  have hfun : (fun t : ℝ => dot3 (vecF9 (γ t))
      (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) =
      fun t : ℝ => Real.exp (γ t 1 + 2 * γ t 2) *
          deriv (fun s : ℝ => γ s 0) t +
        (γ t 0 * Real.exp (γ t 1 + 2 * γ t 2)) *
          deriv (fun s : ℝ => γ s 1) t +
        (2 * γ t 0 * Real.exp (γ t 1 + 2 * γ t 2)) *
          deriv (fun s : ℝ => γ s 2) t := by
    funext t
    simp only [dot3, Fin.sum_univ_three]
    rw [vecF9_apply_0, vecF9_apply_1, vecF9_apply_2]
  rw [hfun]
  exact (hterm1.add hterm2).add hterm3

private lemma lineIntegral9_eq_potential (γ : ℝ → P3) (a b : ℝ)
    (_hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (ha : γ a = start9) (hb : γ b = end9) :
    lineIntegral9 γ a b = -Real.exp 1 - Real.exp (-1) := by
  unfold lineIntegral9
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => phi9 (γ s))
      (dot3 (vecF9 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) t :=
    fun t _ => hasDerivAt_phi9_comp γ hγ t
  have hint : IntervalIntegrable (fun t : ℝ => dot3 (vecF9 (γ t))
      (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) volume a b :=
    (integrand9_continuous γ hγ).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC, ha, hb]
  simp [phi9, start9, end9]

private lemma lineIntegral9_curve9 :
    lineIntegral9 curve9 0 Real.pi = -Real.exp 1 - Real.exp (-1) :=
  lineIntegral9_eq_potential curve9 0 Real.pi (by positivity) curve9_contDiff
    curve9_zero curve9_pi

theorem p9 : p9_stmt := by
  unfold p9_stmt
  refine ⟨isPotential9_phi9, curve9_zero, curve9_pi, ?_, lineIntegral9_curve9, ?_⟩
  · intro t
    exact ⟨curve9_ellipsoid t, curve9_plane t⟩
  · intro γ a b hab hγ ha hb _hcurves
    exact lineIntegral9_eq_potential γ a b hab hγ ha hb

end

end awesome_exams.ma127.final.y2023_fall.p9
