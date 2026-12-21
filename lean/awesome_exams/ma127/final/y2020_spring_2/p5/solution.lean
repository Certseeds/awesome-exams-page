module

public import awesome_exams.ma127.final.y2020_spring_2.p5.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p5

open Filter
open scoped Topology

public section

private lemma sin_pos_on_interval {s : ℝ} (hs0 : 0 < s) (hs1 : s < Real.pi / 2) :
    0 < Real.sin s :=
  Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])

private lemma cos_pos_on_interval {s : ℝ} (hs0 : 0 < s) (hs1 : s < Real.pi / 2) :
    0 < Real.cos s :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs1⟩

private lemma deriv_cos_cube (t : ℝ) :
    deriv (fun s : ℝ => (Real.cos s) ^ 3) t = -3 * (Real.cos t) ^ 2 * Real.sin t := by
  have h : HasDerivAt (fun s : ℝ => (Real.cos s) ^ 3) (-3 * (Real.cos t) ^ 2 * Real.sin t) t := by
    have hcomp := HasDerivAt.comp t (hasDerivAt_pow 3 (Real.cos t)) (Real.hasDerivAt_cos t)
    convert hcomp using 1
    · funext s
      simp
    · norm_num
  exact h.deriv

private lemma deriv_sin_cube (t : ℝ) :
    deriv (fun s : ℝ => (Real.sin s) ^ 3) t = 3 * (Real.sin t) ^ 2 * Real.cos t := by
  have h : HasDerivAt (fun s : ℝ => (Real.sin s) ^ 3) (3 * (Real.sin t) ^ 2 * Real.cos t) t := by
    have hcomp := HasDerivAt.comp t (hasDerivAt_pow 3 (Real.sin t)) (Real.hasDerivAt_sin t)
    convert hcomp using 1
    · funext s
      simp
  exact h.deriv

private lemma derivVec5_curve5 (t : ℝ) :
    derivVec5 curve5 t =
      ![-3 * (Real.cos t) ^ 2 * Real.sin t, 3 * (Real.sin t) ^ 2 * Real.cos t, 0] := by
  funext i
  fin_cases i <;> simp [derivVec5, curve5]

private lemma normV5_mk (a b c : ℝ) :
    normV5 ![a, b, c] = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  simp [normV5]

private lemma normV5_deriv_curve5 {s : ℝ} (hs0 : 0 < s) (hs1 : s < Real.pi / 2) :
    normV5 (derivVec5 curve5 s) = 3 * Real.sin s * Real.cos s := by
  have hsin := sin_pos_on_interval hs0 hs1
  have hcos := cos_pos_on_interval hs0 hs1
  rw [derivVec5_curve5, normV5_mk]
  have hsc := Real.sin_sq_add_cos_sq s
  have hrad : (-3 * Real.cos s ^ 2 * Real.sin s) ^ 2 +
      (3 * Real.sin s ^ 2 * Real.cos s) ^ 2 + (0 : ℝ) ^ 2 =
      (3 * Real.sin s * Real.cos s) ^ 2 := by
    calc
      (-3 * Real.cos s ^ 2 * Real.sin s) ^ 2 +
          (3 * Real.sin s ^ 2 * Real.cos s) ^ 2 + (0 : ℝ) ^ 2
          = 9 * (Real.sin s * Real.cos s) ^ 2 *
              (Real.sin s ^ 2 + Real.cos s ^ 2) := by ring
      _ = 9 * (Real.sin s * Real.cos s) ^ 2 := by rw [hsc, mul_one]
      _ = (3 * Real.sin s * Real.cos s) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (le_of_lt (mul_pos (mul_pos three_pos hsin) hcos))]

private lemma unitTangent5_eq_of_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < Real.pi / 2) :
    unitTangent5 s = ![-Real.cos s, Real.sin s, 0] := by
  have hsin := sin_pos_on_interval hs0 hs1
  have hcos := cos_pos_on_interval hs0 hs1
  unfold unitTangent5
  rw [normV5_deriv_curve5 hs0 hs1, derivVec5_curve5]
  funext i
  fin_cases i
  · simp [Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hsin, ne_of_gt hcos]
  · simp [Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hsin, ne_of_gt hcos]
  · simp [Pi.smul_apply, smul_eq_mul]

private lemma derivVec5_unitTangent5_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    derivVec5 unitTangent5 t = ![Real.sin t, Real.cos t, 0] := by
  have hev : unitTangent5 =ᶠ[𝓝 t] fun s => ![-Real.cos s, Real.sin s, 0] := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    exact unitTangent5_eq_of_pos hs.1 hs.2
  funext i
  fin_cases i
  · have hevi : (fun s : ℝ => unitTangent5 s 0) =ᶠ[𝓝 t] fun s : ℝ => -Real.cos s := by
      filter_upwards [hev] with s hs
      exact congrFun hs 0
    change deriv (fun s : ℝ => unitTangent5 s 0) t = Real.sin t
    rw [hevi.deriv_eq]
    simp
  · have hevi : (fun s : ℝ => unitTangent5 s 1) =ᶠ[𝓝 t] fun s : ℝ => Real.sin s := by
      filter_upwards [hev] with s hs
      exact congrFun hs 1
    change deriv (fun s : ℝ => unitTangent5 s 1) t = Real.cos t
    rw [hevi.deriv_eq]
    simp
  · have hevi : (fun s : ℝ => unitTangent5 s 2) =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hev] with s hs
      exact congrFun hs 2
    change deriv (fun s : ℝ => unitTangent5 s 2) t = 0
    rw [hevi.deriv_eq]
    simp

private lemma normV5_derivVec5_unitTangent5 {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    normV5 (derivVec5 unitTangent5 t) = 1 := by
  rw [derivVec5_unitTangent5_eq ht0 ht1, normV5_mk]
  have hsc := Real.sin_sq_add_cos_sq t
  have h1 : Real.sin t ^ 2 + Real.cos t ^ 2 + (0 : ℝ) ^ 2 = 1 := by
    rw [hsc]
    ring
  rw [h1]
  norm_num

theorem p5 : p5_stmt := by
  intro t ht0 ht1
  have hnormT := normV5_derivVec5_unitTangent5 ht0 ht1
  have hnormr := normV5_deriv_curve5 ht0 ht1
  constructor
  · unfold curvature5
    rw [hnormT, hnormr]
  · unfold principalNormal5 expectedNormal5
    rw [hnormT, derivVec5_unitTangent5_eq ht0 ht1]
    simp

end

end awesome_exams.ma127.final.y2020_spring_2.p5
