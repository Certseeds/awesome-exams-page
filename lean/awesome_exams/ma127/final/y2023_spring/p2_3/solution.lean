module

public import awesome_exams.ma127.final.y2023_spring.p2_3.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p2_3

public section

private lemma hasDerivAt_exp_mul_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s * Real.cos s)
      (Real.exp t * (Real.cos t - Real.sin t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
  convert he.mul hc using 1
  ring

private lemma hasDerivAt_exp_mul_sin (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s * Real.sin s)
      (Real.exp t * (Real.sin t + Real.cos t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
  convert he.mul hs using 1
  ring

private lemma hasDerivAt_exp_mul_cos_sub_sin (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s * (Real.cos s - Real.sin s))
      (-2 * Real.exp t * Real.sin t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
  have hsub : HasDerivAt (fun s : ℝ => Real.cos s - Real.sin s)
      (-Real.sin t - Real.cos t) t := hc.sub hs
  convert he.mul hsub using 1
  ring

private lemma hasDerivAt_exp_mul_sin_add_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s * (Real.sin s + Real.cos s))
      (2 * Real.exp t * Real.cos t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
  have hadd : HasDerivAt (fun s : ℝ => Real.sin s + Real.cos s)
      (Real.cos t + -Real.sin t) t := hs.add hc
  convert he.mul hadd using 1
  ring

private lemma vel23_eq (t : ℝ) :
    vel23 t = ![Real.exp t * (Real.cos t - Real.sin t),
      Real.exp t * (Real.sin t + Real.cos t), 0] := by
  funext i
  fin_cases i
  · change deriv (fun s : ℝ => curve23 s 0) t = Real.exp t * (Real.cos t - Real.sin t)
    simpa [curve23] using (hasDerivAt_exp_mul_cos t).deriv
  · change deriv (fun s : ℝ => curve23 s 1) t = Real.exp t * (Real.sin t + Real.cos t)
    simpa [curve23] using (hasDerivAt_exp_mul_sin t).deriv
  · change deriv (fun s : ℝ => curve23 s 2) t = 0
    simp [curve23]

private lemma acc23_eq (t : ℝ) :
    acc23 t = ![-2 * Real.exp t * Real.sin t, 2 * Real.exp t * Real.cos t, 0] := by
  funext i
  fin_cases i
  · change deriv (fun s : ℝ => vel23 s 0) t = -2 * Real.exp t * Real.sin t
    have h : (fun s : ℝ => vel23 s 0) =
        fun s : ℝ => Real.exp s * (Real.cos s - Real.sin s) := by
      funext s
      rw [vel23_eq]
      simp
    rw [h]
    exact (hasDerivAt_exp_mul_cos_sub_sin t).deriv
  · change deriv (fun s : ℝ => vel23 s 1) t = 2 * Real.exp t * Real.cos t
    have h : (fun s : ℝ => vel23 s 1) =
        fun s : ℝ => Real.exp s * (Real.sin s + Real.cos s) := by
      funext s
      rw [vel23_eq]
      simp
    rw [h]
    exact (hasDerivAt_exp_mul_sin_add_cos t).deriv
  · change deriv (fun s : ℝ => vel23 s 2) t = 0
    have h : (fun s : ℝ => vel23 s 2) = fun _ : ℝ => (0 : ℝ) := by
      funext s
      rw [vel23_eq]
      simp
    rw [h]
    simp

private lemma exp_mul_exp (t : ℝ) : Real.exp t * Real.exp t = Real.exp (2 * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma cross23_eq (t : ℝ) :
    cross3 (vel23 t) (acc23 t) = ![0, 0, 2 * Real.exp (2 * t)] := by
  rw [vel23_eq, acc23_eq]
  funext i
  fin_cases i
  · change (Real.exp t * (Real.sin t + Real.cos t)) * 0 -
      0 * (2 * Real.exp t * Real.cos t) = 0
    ring
  · change 0 * (-2 * Real.exp t * Real.sin t) -
      (Real.exp t * (Real.cos t - Real.sin t)) * 0 = 0
    ring
  · change (Real.exp t * (Real.cos t - Real.sin t)) * (2 * Real.exp t * Real.cos t) -
      (Real.exp t * (Real.sin t + Real.cos t)) * (-2 * Real.exp t * Real.sin t) =
      2 * Real.exp (2 * t)
    have hexp := exp_mul_exp t
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linear_combination (2 * Real.exp (2 * t)) * htrig +
      (2 * (Real.cos t ^ 2 + Real.sin t ^ 2)) * hexp

private lemma norm_cross23 (t : ℝ) :
    norm3 (cross3 (vel23 t) (acc23 t)) = 2 * Real.exp (2 * t) := by
  rw [cross23_eq]
  unfold norm3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (2 * Real.exp (2 * t)) ^ 2 =
      (2 * Real.exp (2 * t)) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

private lemma norm_vel23 (t : ℝ) :
    norm3 (vel23 t) = Real.sqrt 2 * Real.exp t := by
  rw [vel23_eq]
  unfold norm3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hexp : Real.exp t * Real.exp t = Real.exp (2 * t) := exp_mul_exp t
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hsum : (Real.exp t * (Real.cos t - Real.sin t)) ^ 2 +
      (Real.exp t * (Real.sin t + Real.cos t)) ^ 2 + 0 ^ 2 = 2 * Real.exp (2 * t) := by
    rw [show (Real.exp t * (Real.cos t - Real.sin t)) ^ 2 +
      (Real.exp t * (Real.sin t + Real.cos t)) ^ 2 + 0 ^ 2 =
      (Real.exp t * (Real.cos t - Real.sin t)) ^ 2 +
      (Real.exp t * (Real.sin t + Real.cos t)) ^ 2 by ring]
    linear_combination (2 * Real.exp t * Real.exp t) * htrig + 2 * hexp
  rw [hsum]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (Real.exp (2 * t))]
  have he2 : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [sq, hexp]
  rw [← he2, Real.sqrt_sq (Real.exp_pos t).le]

theorem p2_3 : p2_3_stmt := by
  intro t
  unfold curvature23
  rw [norm_cross23, norm_vel23]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add, sq]
  rw [he2]
  have hpos : Real.sqrt 2 * Real.exp t ≠ 0 := by positivity
  field_simp
  exact hsq.symm

end

end awesome_exams.ma127.final.y2023_spring.p2_3
