module

public import awesome_exams.ma127.midterm.y2025_spring.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_3

@[expose] public section

open Filter
open scoped Topology

theorem p1_3 : p1_3_stmt := by
  intro t
  have hd0 : deriv (fun s : ℝ => r13 s 0) t = Real.exp t * (Real.cos t - Real.sin t) := by
    have h := ((Real.hasDerivAt_exp t).mul (Real.hasDerivAt_cos t)).deriv
    rw [show (fun s : ℝ => r13 s 0) = (fun s : ℝ => Real.exp s * Real.cos s) by
      funext s; simp [r13]]
    calc deriv (fun s : ℝ => Real.exp s * Real.cos s) t =
          deriv (Real.exp * Real.cos) t := by congr 1
      _ = Real.exp t * Real.cos t + Real.exp t * (-Real.sin t) := h
      _ = Real.exp t * (Real.cos t - Real.sin t) := by ring
  have hd1 : deriv (fun s : ℝ => r13 s 1) t = Real.exp t * (Real.sin t + Real.cos t) := by
    have h := ((Real.hasDerivAt_exp t).mul (Real.hasDerivAt_sin t)).deriv
    rw [show (fun s : ℝ => r13 s 1) = (fun s : ℝ => Real.exp s * Real.sin s) by
      funext s; simp [r13]]
    calc deriv (fun s : ℝ => Real.exp s * Real.sin s) t =
          deriv (Real.exp * Real.sin) t := by congr 1
      _ = Real.exp t * Real.sin t + Real.exp t * Real.cos t := h
      _ = Real.exp t * (Real.sin t + Real.cos t) := by ring
  have hderiv : deriv r13 t = ![Real.exp t * (Real.cos t - Real.sin t),
      Real.exp t * (Real.sin t + Real.cos t)] := by
    rw [deriv_pi]
    · funext i
      fin_cases i <;> simp [hd0, hd1]
    · intro i
      fin_cases i <;> simp [r13]
  have hsum : (∑ i : Fin 2, r13 t i * (deriv r13 t) i) = Real.exp t ^ 2 := by
    rw [hderiv]
    norm_num [Fin.sum_univ_two, r13]
    rw [show Real.exp t * Real.cos t * (Real.exp t * (Real.cos t - Real.sin t)) +
        Real.exp t * Real.sin t * (Real.exp t * (Real.sin t + Real.cos t)) =
        Real.exp t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) by ring]
    rw [add_comm (Real.cos t ^ 2), Real.sin_sq_add_cos_sq]
    ring
  have hnorm1 : eNorm2 (r13 t) = Real.exp t := by
    unfold eNorm2
    simp only [r13, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : (Real.exp t * Real.cos t) ^ 2 + (Real.exp t * Real.sin t) ^ 2 = Real.exp t ^ 2 := by
      rw [show (Real.exp t * Real.cos t) ^ 2 + (Real.exp t * Real.sin t) ^ 2 =
          Real.exp t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) by ring]
      rw [add_comm (Real.cos t ^ 2), Real.sin_sq_add_cos_sq]
      ring
    rw [h, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos t)]
  have hnorm2 : eNorm2 (deriv r13 t) = Real.sqrt 2 * Real.exp t := by
    unfold eNorm2
    rw [hderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : (Real.exp t * (Real.cos t - Real.sin t)) ^ 2 +
        (Real.exp t * (Real.sin t + Real.cos t)) ^ 2 = 2 * Real.exp t ^ 2 := by
      have hc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      ring_nf
      rw [hc]
      ring
    rw [h]
    rw [show (2 : ℝ) * Real.exp t ^ 2 = (Real.sqrt 2 * Real.exp t) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  rw [hsum, hnorm1, hnorm2, Real.cos_pi_div_four]
  have he : 0 < Real.exp t := Real.exp_pos t
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [he.ne', hs.ne', hsq]
  exact hsq.symm

end

end awesome_exams.ma127.midterm.y2025_spring.p1_3
