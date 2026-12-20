module

public import awesome_exams.ma117.final.y2023_fall.p2_4.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p2_4

open MeasureTheory Set
open scoped Interval

public section

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  intro a ha
  let f : ℝ → ℝ := fun θ => a * Real.sin θ
  let f' : ℝ → ℝ := fun θ => a * Real.cos θ
  let g : ℝ → ℝ := fun x => x ^ 2 * Real.sqrt (a ^ 2 - x ^ 2)
  have hderiv_f : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' θ) θ := by
    intro θ hθ
    have h := (Real.hasDerivAt_sin θ).const_mul a
    convert h using 1
  have hf'cont : ContinuousOn f' (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
    have hc : Continuous f' := by
      unfold f'
      fun_prop
    exact hc.continuousOn
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := f) (f' := f') (g := g) hderiv_f hf'cont hg
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f (Real.pi / 2) = a := by simp [f]
  rw [hf0, hfpi] at hsub
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), (g ∘ f) θ * f' θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        a ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      have h := hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at h
      exact h
    have hcos_nonneg : 0 ≤ Real.cos θ := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [hθ'.1, hθ'.2, Real.pi_pos]
    have hsq : a ^ 2 - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 := by
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [show (a * Real.cos θ) ^ 2 = a ^ 2 * Real.cos θ ^ 2 by ring]
      rw [hc2]
      ring
    have hsqrt : Real.sqrt (a ^ 2 - (a * Real.sin θ) ^ 2) = a * Real.cos θ := by
      rw [hsq, Real.sqrt_sq (mul_nonneg ha.le hcos_nonneg)]
    simp only [Function.comp_apply, g, f, f']
    rw [hsqrt]
    ring
  have hsinint : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * Real.cos θ ^ 2) = Real.pi / 16 := by
    rw [integral_sin_sq_mul_cos_sq]
    have h4b : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    have h4a : (4 : ℝ) * 0 = 0 := by norm_num
    rw [h4b, h4a, Real.sin_two_pi, Real.sin_zero]
    ring
  calc
    (∫ x in (0 : ℝ)..a, integrand2_4 a x)
        = ∫ θ in (0 : ℝ)..(Real.pi / 2), (g ∘ f) θ * f' θ := by
          rw [hsub]
          rfl
    _ = ∫ θ in (0 : ℝ)..(Real.pi / 2),
          a ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) := hcongr
    _ = a ^ 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * Real.cos θ ^ 2 :=
        intervalIntegral.integral_const_mul (a ^ 4) _
    _ = a ^ 4 * (Real.pi / 16) := by rw [hsinint]
    _ = a ^ 4 * Real.pi / 16 := by ring

end

end awesome_exams.ma117.final.y2023_fall.p2_4
