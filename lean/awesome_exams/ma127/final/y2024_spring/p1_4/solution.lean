module

public import awesome_exams.ma127.final.y2024_spring.p1_4.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p1_4

public section

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  have hfun : f14 = fun x : ℝ => (1 / 2 : ℝ) * (x * Real.sin (2 * x)) := by
    funext x
    unfold f14
    rw [Real.sin_two_mul]
    ring
  rw [hfun]
  rw [iteratedDeriv_const_mul_field (1 / 2 : ℝ) (fun x : ℝ => x * Real.sin (2 * x))]
  have hf : ContDiffAt ℝ (100 : ℕ) (fun x : ℝ => x) 0 := by fun_prop
  have hg : ContDiffAt ℝ (100 : ℕ) (fun x : ℝ => Real.sin (2 * x)) 0 := by fun_prop
  have hprod : (fun x : ℝ => x * Real.sin (2 * x)) =
      (fun x : ℝ => x) * (fun x : ℝ => Real.sin (2 * x)) := by rfl
  rw [hprod, iteratedDeriv_mul hf hg]
  have hsum : (∑ i ∈ Finset.range (100 + 1),
      ((100 : ℕ).choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x) 0 *
        iteratedDeriv (100 - i) (fun x : ℝ => Real.sin (2 * x)) 0) =
      100 * iteratedDeriv 99 (fun x : ℝ => Real.sin (2 * x)) 0 := by
    rw [Finset.sum_eq_single 1]
    · norm_num
    · intro i hi hne
      have hid : iteratedDeriv i (fun x : ℝ => x) 0 = 0 := by
        by_cases h0 : i = 0
        · subst i
          simp [iteratedDeriv_fun_id]
        · by_cases h1 : i = 1
          · exact (hne h1).elim
          · simp [iteratedDeriv_fun_id, h0, h1]
      rw [hid]
      ring
    · intro h
      simp at h
  rw [hsum]
  have hcomp0 : iteratedDeriv 99 (fun x : ℝ => Real.sin (2 * x)) 0 = -(2 : ℝ) ^ 99 := by
    have hcomp : iteratedDeriv 99 (fun x : ℝ => Real.sin (2 * x)) 0 =
        (2 : ℝ) ^ 99 * iteratedDeriv 99 Real.sin (2 * 0) := by
      simpa using congrFun (iteratedDeriv_comp_const_mul (n := 99) (f := Real.sin)
        Real.contDiff_sin (2 : ℝ)) 0
    rw [hcomp]
    norm_num only [mul_zero]
    have hodd : iteratedDeriv 99 Real.sin 0 = -1 := by
      have h := Real.iteratedDeriv_odd_sin 49
      have h99 : (99 : ℕ) = 2 * 49 + 1 := by norm_num
      rw [h99, h]
      norm_num
    rw [hodd]
    ring
  rw [hcomp0]
  norm_num

end

end awesome_exams.ma127.final.y2024_spring.p1_4
