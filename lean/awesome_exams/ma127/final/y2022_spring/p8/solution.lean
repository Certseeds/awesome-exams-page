module

public import awesome_exams.ma127.final.y2022_spring.p8.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p8

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma curve8_zero (θ : ℝ) : curve8 θ 0 = 2 * Real.cos θ := by
  simp [curve8]

private lemma curve8_one (θ : ℝ) : curve8 θ 1 = 2 + 2 * Real.sin θ := by
  simp [curve8]

private lemma curve8_two (θ : ℝ) : curve8 θ 2 = 2 + 2 * Real.sin θ := by
  simp [curve8]

private lemma vecF8_zero (p : P3) :
    vecF8 p 0 = p 1 ^ 2 + Real.exp (Real.exp (p 0)) := by
  simp [vecF8]

private lemma vecF8_one (p : P3) :
    vecF8 p 1 = p 0 * p 1 + Real.cos (p 1) := by
  simp [vecF8]

private lemma vecF8_two (p : P3) : vecF8 p 2 = p 0 * p 2 := by
  simp [vecF8]

private lemma deriv_curve8_zero (θ : ℝ) :
    deriv (fun t : ℝ => curve8 t 0) θ = -2 * Real.sin θ := by
  have hfun : (fun t : ℝ => curve8 t 0) = fun t : ℝ => 2 * Real.cos t := by
    funext t
    simp [curve8]
  rw [hfun]
  have h := (Real.hasDerivAt_cos θ).const_mul 2
  rw [h.deriv]
  ring

private lemma deriv_curve8_one (θ : ℝ) :
    deriv (fun t : ℝ => curve8 t 1) θ = 2 * Real.cos θ := by
  have hfun : (fun t : ℝ => curve8 t 1) = fun t : ℝ => 2 + 2 * Real.sin t := by
    funext t
    simp [curve8]
  rw [hfun]
  have h := ((Real.hasDerivAt_sin θ).const_mul 2).const_add 2
  rw [h.deriv]

private lemma deriv_curve8_two (θ : ℝ) :
    deriv (fun t : ℝ => curve8 t 2) θ = 2 * Real.cos θ := by
  have hfun : (fun t : ℝ => curve8 t 2) = fun t : ℝ => 2 + 2 * Real.sin t := by
    funext t
    simp [curve8]
  rw [hfun]
  have h := ((Real.hasDerivAt_sin θ).const_mul 2).const_add 2
  rw [h.deriv]

private noncomputable def G8 (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t)

private lemma G8_hasDerivAt (x : ℝ) :
    HasDerivAt G8 (Real.exp (Real.exp x)) x := by
  have hcont : Continuous fun t : ℝ => Real.exp (Real.exp t) :=
    Real.continuous_exp.comp (Real.continuous_exp.comp continuous_id)
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (Real.exp t)) volume (0 : ℝ) x :=
    hcont.intervalIntegrable _ _
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

private noncomputable def psi8 (x y : ℝ) : ℝ :=
  x * (y * y) + Real.sin y + G8 x

private lemma integrand8_eq (θ : ℝ) :
    dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ) =
      ((2 + 2 * Real.sin θ) ^ 2 + Real.exp (Real.exp (2 * Real.cos θ))) * (-2 * Real.sin θ) +
        ((2 * Real.cos θ) * (2 + 2 * Real.sin θ) + Real.cos (2 + 2 * Real.sin θ)) *
          (2 * Real.cos θ) +
        ((2 * Real.cos θ) * (2 + 2 * Real.sin θ)) * (2 * Real.cos θ) := by
  simp only [dot3, Fin.sum_univ_three, vecF8_zero, vecF8_one, vecF8_two,
    deriv_curve8_zero, deriv_curve8_one, deriv_curve8_two]
  simp only [curve8_zero, curve8_one, curve8_two]

set_option maxHeartbeats 1000000 in
-- 复合 G8 的链式法则在类型检查时需要展开区间积分定义，默认心跳上限不足。
private lemma psi_curve_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => psi8 (2 * Real.cos θ) (2 + 2 * Real.sin θ))
      (dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ)) θ := by
  have hx : HasDerivAt (fun θ : ℝ => 2 * Real.cos θ) (-2 * Real.sin θ) θ := by
    have h := (Real.hasDerivAt_cos θ).const_mul 2
    exact h.congr_deriv (by ring)
  have hy : HasDerivAt (fun θ : ℝ => 2 + 2 * Real.sin θ) (2 * Real.cos θ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul 2).const_add 2
  have hGx : HasDerivAt (fun θ : ℝ => G8 (2 * Real.cos θ))
      (Real.exp (Real.exp (2 * Real.cos θ)) * (-2 * Real.sin θ)) θ := by
    have h := (G8_hasDerivAt (2 * Real.cos θ)).comp θ hx
    simpa [Function.comp_def] using h
  have hterm1 := hx.mul (hy.mul hy)
  have hterm2 := hy.sin
  have hsum := hterm1.add (hterm2.add hGx)
  have hfun_eq : (fun θ : ℝ => psi8 (2 * Real.cos θ) (2 + 2 * Real.sin θ)) =
      ((fun θ : ℝ => 2 * Real.cos θ) *
          ((fun θ : ℝ => 2 + 2 * Real.sin θ) * (fun θ : ℝ => 2 + 2 * Real.sin θ))) +
        ((fun θ : ℝ => Real.sin (2 + 2 * Real.sin θ)) +
          (fun θ : ℝ => G8 (2 * Real.cos θ))) := by
    funext θ
    simp only [psi8, Pi.mul_apply, Pi.add_apply]
    ring
  rw [hfun_eq, integrand8_eq]
  refine hsum.congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

private lemma line8_integrand_continuous :
    Continuous fun θ : ℝ =>
      dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ) := by
  have hfun : (fun θ : ℝ =>
      dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ)) =
      fun θ : ℝ =>
        ((2 + 2 * Real.sin θ) ^ 2 + Real.exp (Real.exp (2 * Real.cos θ))) * (-2 * Real.sin θ) +
          ((2 * Real.cos θ) * (2 + 2 * Real.sin θ) + Real.cos (2 + 2 * Real.sin θ)) *
            (2 * Real.cos θ) +
          ((2 * Real.cos θ) * (2 + 2 * Real.sin θ)) * (2 * Real.cos θ) := by
    funext θ
    exact integrand8_eq θ
  rw [hfun]
  fun_prop

theorem p8 : p8_stmt := by
  constructor
  · intro θ
    rw [curve8_zero, curve8_one, curve8_two]
    refine ⟨?_, rfl⟩
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  · unfold lineIntegral8
    have hint : IntervalIntegrable
        (fun θ : ℝ =>
          dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ))
        volume (0 : ℝ) (2 * Real.pi) :=
      line8_integrand_continuous.intervalIntegrable _ _
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun θ : ℝ => psi8 (2 * Real.cos θ) (2 + 2 * Real.sin θ))
          (dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ)) θ :=
      fun θ _ => psi_curve_hasDerivAt θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [psi8, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, add_zero, sub_self]

end

end awesome_exams.ma127.final.y2022_spring.p8
