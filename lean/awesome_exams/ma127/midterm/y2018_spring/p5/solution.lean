module

public import awesome_exams.ma127.midterm.y2018_spring.p5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p5

@[expose] public section

private lemma euclidNorm5_vec3 (x y z : ℝ) :
    euclidNorm5 ![x, y, z] = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold euclidNorm5
  simp

private lemma cross5 (a b t : ℝ) :
    crossProduct (vel5 a b t) (acc5 a b t) =
      ![a * b * Real.sin t, -(a * b * Real.cos t), a ^ 2] := by
  rw [cross_apply]
  funext i
  fin_cases i
  · simp [vel5, acc5]
    ring
  · simp [vel5, acc5]
    ring
  · simp [vel5, acc5]
    linear_combination (a ^ 2) * Real.sin_sq_add_cos_sq t

private lemma norm_vel5 (a b t : ℝ) :
    euclidNorm5 (vel5 a b t) = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hvel : vel5 a b t = ![-a * Real.sin t, a * Real.cos t, b] := rfl
  rw [hvel, euclidNorm5_vec3]
  congr 1
  linear_combination (a ^ 2) * Real.sin_sq_add_cos_sq t

private lemma norm_cross5 (a b t : ℝ) (ha : 0 ≤ a) :
    euclidNorm5 (crossProduct (vel5 a b t) (acc5 a b t)) =
      a * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [cross5, euclidNorm5_vec3]
  have hinside :
      (a * b * Real.sin t) ^ 2 + (-(a * b * Real.cos t)) ^ 2 + (a ^ 2) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) := by
    linear_combination (a ^ 2 * b ^ 2) * Real.sin_sq_add_cos_sq t
  rw [hinside, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma norm_acc5 (a b t : ℝ) (ha : 0 < a) :
    euclidNorm5 (acc5 a b t) = a := by
  have hacc : acc5 a b t = ![-a * Real.cos t, -a * Real.sin t, 0] := rfl
  rw [hacc, euclidNorm5_vec3]
  have hinside :
      (-a * Real.cos t) ^ 2 + (-a * Real.sin t) ^ 2 + (0 : ℝ) ^ 2 = a ^ 2 := by
    linear_combination (a ^ 2) * Real.sin_sq_add_cos_sq t
  rw [hinside, Real.sqrt_sq (le_of_lt ha)]

private lemma curvature5_eq (a b t : ℝ) (ha : 0 ≤ a) (hne : a ^ 2 + b ^ 2 ≠ 0) :
    curvature5 a b t = a / (a ^ 2 + b ^ 2) := by
  unfold curvature5
  rw [norm_cross5 a b t ha, norm_vel5]
  set s := Real.sqrt (a ^ 2 + b ^ 2) with hsdef
  have hsum_nonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsum_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne hsum_nonneg (Ne.symm hne)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hsum_nonneg
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hs3 : s ^ 3 = s * (a ^ 2 + b ^ 2) := by
    calc
      s ^ 3 = s * s ^ 2 := by ring
      _ = s * (a ^ 2 + b ^ 2) := by rw [hs2]
  rw [hs3]
  field_simp [hs0]

private lemma normal5_eq (a b t : ℝ) (ha : 0 < a) :
    normal5 a b t = ![-(Real.cos t), -(Real.sin t), 0] := by
  unfold normal5
  rw [norm_acc5 a b t ha]
  have ha0 : a ≠ 0 := ha.ne'
  funext i
  fin_cases i
  · simp [acc5]
    field_simp [ha0]
  · simp [acc5]
    field_simp [ha0]
  · simp [acc5]

theorem p5 : p5_stmt := by
  intro a b t ha _ hne
  exact ⟨curvature5_eq a b t ha hne, fun hpos => normal5_eq a b t hpos⟩

end

end awesome_exams.ma127.midterm.y2018_spring.p5
