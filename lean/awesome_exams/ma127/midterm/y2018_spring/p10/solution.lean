module

public import awesome_exams.ma127.midterm.y2018_spring.p10.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p10

@[expose] public section

private lemma fx10_eq (x y : ℝ) : fx10 x y = Real.exp y := by
  unfold fx10
  have hfun : (fun t : ℝ => f10 t y) = fun t : ℝ => t * Real.exp y := by
    funext t
    rfl
  rw [hfun]
  simp

private lemma fy10_eq (x y : ℝ) : fy10 x y = x * Real.exp y := by
  unfold fy10
  have hfun : (fun s : ℝ => f10 x s) = fun s : ℝ => x * Real.exp s := by
    funext s
    rfl
  rw [hfun]
  simp

private lemma fxx10_eq (x y : ℝ) : fxx10 x y = 0 := by
  unfold fxx10
  have hfun : (fun t : ℝ => fx10 t y) = fun _ : ℝ => Real.exp y := by
    funext t
    rw [fx10_eq]
  rw [hfun]
  simp

private lemma fxy10_eq (x y : ℝ) : fxy10 x y = Real.exp y := by
  unfold fxy10
  have hfun : (fun s : ℝ => fx10 x s) = Real.exp := by
    funext s
    rw [fx10_eq]
  rw [hfun]
  exact (Real.hasDerivAt_exp y).deriv

private lemma fyy10_eq (x y : ℝ) : fyy10 x y = x * Real.exp y := by
  unfold fyy10
  have hfun : (fun s : ℝ => fy10 x s) = fun s : ℝ => x * Real.exp s := by
    funext s
    rw [fy10_eq]
  rw [hfun]
  simp

private lemma fxxx10_eq (x y : ℝ) : fxxx10 x y = 0 := by
  unfold fxxx10
  have hfun : (fun t : ℝ => fxx10 t y) = fun _ : ℝ => (0 : ℝ) := by
    funext t
    rw [fxx10_eq]
  rw [hfun]
  simp

private lemma fxxy10_eq (x y : ℝ) : fxxy10 x y = 0 := by
  unfold fxxy10
  have hfun : (fun s : ℝ => fxx10 x s) = fun _ : ℝ => (0 : ℝ) := by
    funext s
    rw [fxx10_eq]
  rw [hfun]
  simp

private lemma fxyy10_eq (x y : ℝ) : fxyy10 x y = Real.exp y := by
  unfold fxyy10
  have hfun : (fun s : ℝ => fxy10 x s) = Real.exp := by
    funext s
    rw [fxy10_eq]
  rw [hfun]
  exact (Real.hasDerivAt_exp y).deriv

private lemma fyyy10_eq (x y : ℝ) : fyyy10 x y = x * Real.exp y := by
  unfold fyyy10
  have hfun : (fun s : ℝ => fyy10 x s) = fun s : ℝ => x * Real.exp s := by
    funext s
    rw [fyy10_eq]
  rw [hfun]
  simp

theorem p10 : p10_stmt := by
  unfold p10_stmt
  constructor
  · intro x y
    simp [quad10, f10, fx10_eq, fy10_eq, fxx10_eq, fxy10_eq, fyy10_eq]
    ring
  · intro x y
    simp [cubic10, quad10, f10, fx10_eq, fy10_eq, fxx10_eq, fxy10_eq, fyy10_eq,
      fxxx10_eq, fxxy10_eq, fxyy10_eq, fyyy10_eq]
    ring

end

end awesome_exams.ma127.midterm.y2018_spring.p10
