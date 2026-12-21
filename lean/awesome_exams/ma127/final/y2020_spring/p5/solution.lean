module

public import awesome_exams.ma127.final.y2020_spring.p5.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p5

open MeasureTheory

public section

private lemma curveVel5_0 (t : ℝ) : curveVel5 t 0 = 12 * Real.cos t := by
  unfold curveVel5
  have hfun : (fun s : ℝ => curve5 s 0) = fun s : ℝ => 12 * Real.sin s := by
    funext s
    simp [curve5]
  change deriv (fun s : ℝ => curve5 s 0) t = 12 * Real.cos t
  rw [hfun]
  have hder := (Real.hasDerivAt_sin t).const_mul 12
  exact hder.deriv

private lemma curveVel5_1 (t : ℝ) : curveVel5 t 1 = 12 * Real.sin t := by
  unfold curveVel5
  have hfun : (fun s : ℝ => curve5 s 1) = fun s : ℝ => (-12) * Real.cos s := by
    funext s
    simp [curve5]
  change deriv (fun s : ℝ => curve5 s 1) t = 12 * Real.sin t
  rw [hfun]
  have hder := (Real.hasDerivAt_cos t).const_mul (-12)
  have hd : HasDerivAt (fun s : ℝ => (-12) * Real.cos s)
      ((-12) * (-Real.sin t)) t := hder
  rw [hd.deriv]
  ring

private lemma curveVel5_2 (t : ℝ) : curveVel5 t 2 = 5 := by
  unfold curveVel5
  have hfun : (fun s : ℝ => curve5 s 2) = fun s : ℝ => 5 * s := by
    funext s
    simp [curve5]
  change deriv (fun s : ℝ => curve5 s 2) t = 5
  rw [hfun]
  have hder := (hasDerivAt_id t).const_mul 5
  simp

private lemma speed5_eq (t : ℝ) : speed5 t = 13 := by
  unfold speed5
  rw [curveVel5_0 t, curveVel5_1 t, curveVel5_2 t]
  have hrad : (12 * Real.cos t) ^ 2 + (12 * Real.sin t) ^ 2 + 5 ^ 2 = (13 : ℝ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hrad]
  exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)

private lemma arcLength5_eq (t : ℝ) : arcLength5 t = 13 * |t| := by
  unfold arcLength5
  have hfun : speed5 = fun _ : ℝ => (13 : ℝ) := by
    funext s
    exact speed5_eq s
  rw [hfun]
  have hint : (∫ s in (0 : ℝ)..t, (13 : ℝ)) = 13 * t := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [hint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13)]

private lemma curve5_two_pi : curve5 (2 * Real.pi) = pointPlus5 := by
  funext i
  fin_cases i
  · simp [curve5, pointPlus5, Real.sin_two_pi]
  · simp [curve5, pointPlus5, Real.cos_two_pi]
  · simp [curve5, pointPlus5]
    ring

private lemma curve5_minus_two_pi : curve5 (-(2 * Real.pi)) = pointMinus5 := by
  funext i
  fin_cases i
  · simp [curve5, pointMinus5, Real.sin_neg, Real.sin_two_pi]
  · simp [curve5, pointMinus5, Real.cos_neg, Real.cos_two_pi]
  · simp [curve5, pointMinus5]
    ring

theorem p5 : p5_stmt := by
  unfold p5_stmt pointSet5
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [arcLength5_eq] at ht
    have h_abs : |t| = 2 * Real.pi := by linarith
    have hb : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rcases (abs_eq hb).mp h_abs with h | h
    · rw [h]
      left
      exact curve5_two_pi
    · rw [h]
      right
      exact curve5_minus_two_pi
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine ⟨2 * Real.pi, curve5_two_pi.symm, ?_⟩
      rw [arcLength5_eq]
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [abs_of_pos hpos]
      ring
    · refine ⟨-(2 * Real.pi), curve5_minus_two_pi.symm, ?_⟩
      rw [arcLength5_eq]
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [abs_neg, abs_of_pos hpos]
      ring

end

end awesome_exams.ma127.final.y2020_spring.p5
