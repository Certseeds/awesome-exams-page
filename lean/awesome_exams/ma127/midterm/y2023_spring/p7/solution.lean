module

public import awesome_exams.ma127.midterm.y2023_spring.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p7

@[expose] public section

set_option linter.flexible false in
private lemma norm_vel7_eq (t : ℝ) : euclidNorm7 (vel7 t) = Real.sqrt 2 := by
  unfold euclidNorm7
  have hsq : (vel7 t 0) ^ 2 + (vel7 t 1) ^ 2 + (vel7 t 2) ^ 2 = 2 := by
    simp [vel7]
    rw [show (Real.sqrt 2 * Real.sin t) ^ 2 = 2 * Real.sin t ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hsq]

private lemma T7_eq (t : ℝ) : T7 t = (1 / Real.sqrt 2) •
      ![-(Real.sqrt 2 * Real.sin t), Real.cos t, Real.cos t] := by
  unfold T7
  rw [norm_vel7_eq t]
  congr 1
  ext i
  fin_cases i <;> simp [vel7]

private lemma hasDerivAt_T7 (t : ℝ) : HasDerivAt T7
    ((1 / Real.sqrt 2) • ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)]) t := by
  have hTeq : T7 = fun x : ℝ => (1 / Real.sqrt 2) •
      ![-(Real.sqrt 2 * Real.sin x), Real.cos x, Real.cos x] := funext T7_eq
  rw [hTeq]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h0 : HasDerivAt (fun x : ℝ => (1 / Real.sqrt 2) * (-(Real.sqrt 2) * Real.sin x))
        ((1 / Real.sqrt 2) * (-(Real.sqrt 2) * Real.cos t)) t :=
      ((Real.hasDerivAt_sin t).const_mul (-(Real.sqrt 2))).const_mul (1 / Real.sqrt 2)
    convert h0 using 1
    · funext x
      simp [neg_mul]
    · simp [neg_mul]
  · have h1 : HasDerivAt (fun x : ℝ => (1 / Real.sqrt 2) * Real.cos x)
        ((1 / Real.sqrt 2) * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (1 / Real.sqrt 2)
    convert h1 using 1
    · funext x
      simp [Pi.smul_apply]
    · simp
  · have h2 : HasDerivAt (fun x : ℝ => (1 / Real.sqrt 2) * Real.cos x)
        ((1 / Real.sqrt 2) * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (1 / Real.sqrt 2)
    convert h2 using 1
    · funext x
      simp [Pi.smul_apply]
    · simp

private lemma deriv_T7_eq (t : ℝ) : deriv T7 t =
    (1 / Real.sqrt 2) • ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)] :=
  (hasDerivAt_T7 t).deriv

set_option linter.flexible false in
private lemma norm_deriv_T7_eq (t : ℝ) :
    euclidNorm7 (deriv T7 t) = 1 := by
  unfold euclidNorm7
  rw [deriv_T7_eq t]
  have hsq :
      (((1 / Real.sqrt 2) •
          ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)] : Fin 3 → ℝ) 0) ^ 2
      + (((1 / Real.sqrt 2) •
          ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)] : Fin 3 → ℝ) 1) ^ 2
      + (((1 / Real.sqrt 2) •
          ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)] : Fin 3 → ℝ) 2) ^ 2 = 1 := by
    simp [Pi.smul_apply]
    have hinv : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_pow, hinv]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hsq, Real.sqrt_one]

private lemma N7_eq (t : ℝ) : N7 t =
    (1 / Real.sqrt 2) • ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)] := by
  unfold N7
  rw [norm_deriv_T7_eq t, deriv_T7_eq t]
  simp

theorem p7_1 : p7_1_stmt := by
  intro t
  exact ⟨T7_eq t, N7_eq t⟩

theorem p7_2 : p7_2_stmt := by
  intro t
  unfold curvature7
  rw [norm_deriv_T7_eq t, norm_vel7_eq t]

end

end awesome_exams.ma127.midterm.y2023_spring.p7
