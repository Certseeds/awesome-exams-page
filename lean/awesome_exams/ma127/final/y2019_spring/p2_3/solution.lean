module

public import awesome_exams.ma127.final.y2019_spring.p2_3.statement
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p2_3

public section

private lemma f2_3_diag (t : ℝ) : f2_3 t t = Real.sqrt 2 * |t| := by
  unfold f2_3
  by_cases ht : t = 0
  · subst ht
    simp
  · have hcond : ¬ (t = 0 ∧ t = 0) := by
      intro h
      exact ht h.1
    simp only [hcond, ite_false]
    have hsq : t ^ 2 + t ^ 2 = 2 * t ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]
    have hsqrt2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hspos : Real.sqrt 2 ≠ 0 := by positivity
    have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
    field_simp [hspos, ht_abs]
    rw [hsqrt2sq, sq_abs]

private lemma abs_f2_3_le (x y : ℝ) : |f2_3 x y| ≤ |x| + |y| := by
  unfold f2_3
  by_cases hxy : x = 0 ∧ y = 0
  · simp [hxy]
  · simp only [hxy, ite_false]
    have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
      rcases not_and_or.mp hxy with hx | hy
      · positivity
      · positivity
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hsq_pos
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    have hnum : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
      have habs : |2 * x * y| = 2 * |x| * |y| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have hsqrt_le : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
    have hsq_eq : x ^ 2 + y ^ 2 = Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [Real.mul_self_sqrt hsq_pos.le]
    nlinarith [hnum, hsqrt_le, hsq_eq, hsqrt_pos]

private lemma continuousAt_f2_3_zero :
    ContinuousAt (fun p : ℝ × ℝ => f2_3 p.1 p.2) ((0 : ℝ), (0 : ℝ)) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro p hp
  have hp' : max |p.1| |p.2| < ε / 2 := by
    simpa [Prod.dist_eq, Real.dist_eq] using hp
  have hx : |p.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hp'
  have hy : |p.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hp'
  have hf0 : f2_3 0 0 = 0 := by simp [f2_3]
  rw [Real.dist_eq, hf0, sub_zero]
  linarith [abs_f2_3_le p.1 p.2]

private lemma hasDerivAt_f2_3_x_zero :
    HasDerivAt (fun x : ℝ => f2_3 x 0) 0 0 := by
  have hfun : (fun x : ℝ => f2_3 x 0) = fun _ => 0 := by
    funext x
    unfold f2_3
    by_cases hx : x = 0 <;> simp [hx]
  rw [hfun]
  exact hasDerivAt_const 0 0

private lemma hasDerivAt_f2_3_y_zero :
    HasDerivAt (fun y : ℝ => f2_3 0 y) 0 0 := by
  have hfun : (fun y : ℝ => f2_3 0 y) = fun _ => 0 := by
    funext y
    unfold f2_3
    by_cases hy : y = 0 <;> simp [hy]
  rw [hfun]
  exact hasDerivAt_const 0 0

private lemma not_differentiableAt_f2_3_zero :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => f2_3 p.1 p.2) ((0 : ℝ), (0 : ℝ)) := by
  intro hF
  have hcomp : DifferentiableAt ℝ (fun t : ℝ => f2_3 t t) (0 : ℝ) := by
    let l : ℝ → ℝ × ℝ := fun t => ((t : ℝ), (t : ℝ))
    have hline : DifferentiableAt ℝ l 0 := by
      dsimp [l]
      fun_prop
    have hcomp' : DifferentiableAt ℝ (fun t : ℝ => f2_3 (l t).1 (l t).2) 0 :=
      (hF.comp (x := (0 : ℝ)) (f := l) hline)
    simpa [l] using hcomp'
  have heq : (fun t : ℝ => f2_3 t t) = fun t : ℝ => Real.sqrt 2 * |t| := by
    funext t
    exact f2_3_diag t
  rw [heq] at hcomp
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have hscaled := hcomp.const_mul ((Real.sqrt 2)⁻¹)
    convert hscaled using 1
    funext t
    have hspos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hspos]
  exact not_differentiableAt_abs_zero habs

theorem p2_3 : p2_3_stmt :=
  ⟨not_differentiableAt_f2_3_zero, continuousAt_f2_3_zero,
    hasDerivAt_f2_3_x_zero, hasDerivAt_f2_3_y_zero⟩

end

end awesome_exams.ma127.final.y2019_spring.p2_3
