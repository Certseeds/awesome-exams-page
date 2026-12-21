module

public import awesome_exams.ma127.final.y2024_spring.p2_4.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p2_4

public section

private lemma partialX_formula (x y : ℝ) :
    partialX24 f24 (x, y) =
      -2 * x * Real.sin (x ^ 2) * Real.exp (Real.cos (x ^ 2)) +
        3 * x ^ 2 * y ^ 2 := by
  unfold partialX24 f24
  dsimp only
  change deriv (fun t : ℝ =>
    Real.exp (Real.cos (t ^ 2)) + t ^ 3 * y ^ 2 +
      Real.log (1 + Real.sqrt (1 + y ^ 4))) x = _
  rw [deriv_fun_add
    (f := fun t : ℝ => Real.exp (Real.cos (t ^ 2)) + t ^ 3 * y ^ 2)
    (g := fun _ : ℝ => Real.log (1 + Real.sqrt (1 + y ^ 4)))
    (by fun_prop) (by fun_prop)]
  rw [deriv_fun_add
    (f := fun t : ℝ => Real.exp (Real.cos (t ^ 2)))
    (g := fun t : ℝ => t ^ 3 * y ^ 2)
    (by fun_prop) (by fun_prop)]
  have hc : deriv (fun _ : ℝ => Real.log (1 + Real.sqrt (1 + y ^ 4))) x = 0 :=
    deriv_const x _
  rw [hc]
  rw [deriv_exp (f := fun t : ℝ => Real.cos (t ^ 2)) (by fun_prop)]
  rw [deriv_cos (f := fun t : ℝ => t ^ 2) (by fun_prop)]
  rw [deriv_fun_pow (f := fun t : ℝ => t) (by fun_prop) 2]
  rw [deriv_fun_mul (c := fun t : ℝ => t ^ 3) (d := fun _ : ℝ => y ^ 2)
    (by fun_prop) (by fun_prop)]
  rw [deriv_fun_pow (f := fun t : ℝ => t) (by fun_prop) 3]
  rw [deriv_const x (y ^ 2)]
  simp [deriv_id'']
  ring

theorem p2_4 : p2_4_stmt := by
  intro p
  obtain ⟨x, y⟩ := p
  change partialXY24 f24 (x, y) = 6 * x ^ 2 * y
  unfold partialXY24 partialY24
  change deriv (fun s : ℝ => partialX24 f24 (x, s)) y = 6 * x ^ 2 * y
  rw [show (fun s : ℝ => partialX24 f24 (x, s)) =
      fun s : ℝ =>
        -2 * x * Real.sin (x ^ 2) * Real.exp (Real.cos (x ^ 2)) +
          3 * x ^ 2 * s ^ 2 from
    funext fun s => partialX_formula x s]
  rw [deriv_fun_add
    (f := fun _ : ℝ => -2 * x * Real.sin (x ^ 2) * Real.exp (Real.cos (x ^ 2)))
    (g := fun s : ℝ => 3 * x ^ 2 * s ^ 2)
    (by fun_prop) (by fun_prop)]
  rw [deriv_const y (-2 * x * Real.sin (x ^ 2) * Real.exp (Real.cos (x ^ 2)))]
  rw [deriv_fun_mul (c := fun _ : ℝ => 3 * x ^ 2) (d := fun s : ℝ => s ^ 2)
    (by fun_prop) (by fun_prop)]
  rw [deriv_const y (3 * x ^ 2)]
  rw [deriv_fun_pow (f := fun t : ℝ => t) (by fun_prop) 2]
  simp [deriv_id'']
  ring

end

end awesome_exams.ma127.final.y2024_spring.p2_4
