module

public import awesome_exams.ma117.midterm.y2022_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_5

open Filter Topology MeasureTheory

public section

private lemma deriv_odd_is_even (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) (x : ℝ) :
    deriv f (-x) = deriv f x := by
  have h1 := deriv_comp_neg (f := f) (x := x)
  have h2 : (fun y => f (-y)) = fun y => -f y := by funext y; exact hf y
  rw [h2] at h1
  have h3 : deriv (fun y => -f y) x = -deriv f x := by
    simpa only [Pi.neg_def] using deriv.neg (f := f) (x := x)
  rw [h3] at h1
  linarith

private lemma deriv_even_is_odd (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h1 := deriv_comp_neg (f := f) (x := x)
  have h2 : (fun y => f (-y)) = f := by funext y; exact hf y
  rw [h2] at h1
  linarith

theorem p2_5 : p2_5_stmt := by
  change iteratedDeriv 4 Real.tan (0 : ℝ) = 0
  let f0 : ℝ → ℝ := Real.tan
  let f1 : ℝ → ℝ := deriv f0
  let f2 : ℝ → ℝ := deriv f1
  let f3 : ℝ → ℝ := deriv f2
  have hiter : iteratedDeriv 4 Real.tan = deriv (deriv (deriv (deriv Real.tan))) := by
    simp [iteratedDeriv_succ]
  rw [hiter]
  change deriv (deriv (deriv (deriv f0))) 0 = 0
  have h0 : ∀ x, f0 (-x) = -f0 x := fun x => Real.tan_neg x
  have h1 : ∀ x, f1 (-x) = f1 x := deriv_odd_is_even f0 h0
  have h2 : ∀ x, f2 (-x) = -f2 x := deriv_even_is_odd f1 h1
  have h3 : ∀ x, f3 (-x) = f3 x := deriv_odd_is_even f2 h2
  have h4 : ∀ x, deriv f3 (-x) = -deriv f3 x := deriv_even_is_odd f3 h3
  have h4zero : deriv f3 (0 : ℝ) = -deriv f3 (0 : ℝ) := by
    simpa using h4 0
  change deriv f3 0 = 0
  linarith

end

end awesome_exams.ma117.midterm.y2022_fall.p2_5
