module

public import awesome_exams.ma127.final.y2020_spring.p1_2.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p1_2

public section

private lemma dirDeriv1_2_eq (x y u1 u2 : ℝ) :
    dirDeriv1_2 x y u1 u2 = Real.cos x * u1 + Real.cos y * u2 := by
  unfold dirDeriv1_2 f1_2
  have hsin1 : HasDerivAt (fun t : ℝ => Real.sin (x + t * u1))
      (Real.cos x * u1) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t * u1) u1 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const u1
      simpa using h.const_add x
    have hcomp := (Real.hasDerivAt_sin (x + (0 : ℝ) * u1)).comp 0 hlin
    simpa [Function.comp_def] using hcomp
  have hsin2 : HasDerivAt (fun t : ℝ => Real.sin (y + t * u2))
      (Real.cos y * u2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => y + t * u2) u2 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const u2
      simpa using h.const_add y
    have hcomp := (Real.hasDerivAt_sin (y + (0 : ℝ) * u2)).comp 0 hlin
    simpa [Function.comp_def] using hcomp
  have hsum : HasDerivAt
      (fun t : ℝ => Real.sin (x + t * u1) + Real.sin (y + t * u2))
      (Real.cos x * u1 + Real.cos y * u2) 0 := by
    have h := hsin1.add hsin2
    exact h
  exact hsum.deriv

theorem p1_2 : p1_2_stmt := by
  intro x y u1 u2 hu
  rw [dirDeriv1_2_eq]
  let L : ℝ := Real.cos x * u1 + Real.cos y * u2
  have hcs : (Real.cos x ^ 2 + Real.cos y ^ 2) * (u1 ^ 2 + u2 ^ 2) - L ^ 2 =
      (Real.cos x * u2 - Real.cos y * u1) ^ 2 := by
    dsimp only [L]
    ring
  have hsq_cosx : Real.cos x ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
  have hsq_cosy : Real.cos y ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.sin y)]
  have hL2 : L ^ 2 ≤ 2 := by
    have h1 : (Real.cos x ^ 2 + Real.cos y ^ 2) * (u1 ^ 2 + u2 ^ 2) ≤ 2 := by
      rw [hu, mul_one]
      linarith
    have h2 : 0 ≤ (Real.cos x * u2 - Real.cos y * u1) ^ 2 := sq_nonneg _
    dsimp only [L]
    nlinarith [hcs, h1, h2]
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hLabs : |L| ≤ Real.sqrt 2 := by
    have h1 : L ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [hsqrt2_sq]; exact hL2
    have h2 := sq_le_sq.mp h1
    simpa [abs_of_nonneg (Real.sqrt_nonneg 2)] using h2
  have hbounds := abs_le.mp hLabs
  dsimp only [L] at hbounds
  exact hbounds

end

end awesome_exams.ma127.final.y2020_spring.p1_2
