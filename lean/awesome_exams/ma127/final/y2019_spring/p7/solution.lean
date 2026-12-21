module

public import awesome_exams.ma127.final.y2019_spring.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p7

public section

private lemma deriv_parabola7_eq (x : ℝ) : deriv parabola7 x = 2 * x := by
  have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hp : parabola7 = fun y : ℝ => y ^ 2 := by
    funext y
    rfl
  rw [hp]
  exact h0.deriv

private lemma deriv_parabola7_eq_fun : deriv parabola7 = fun x : ℝ => 2 * x := by
  funext x
  exact deriv_parabola7_eq x

private lemma deriv2_parabola7_one : deriv (deriv parabola7) 1 = 2 := by
  rw [deriv_parabola7_eq_fun]
  exact (hasDerivAt_const_mul (x := (1 : ℝ)) 2).deriv

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma curvature_parabola7_one :
    curvatureGraph7 parabola7 1 = 2 / (5 * Real.sqrt 5) := by
  unfold curvatureGraph7
  have hd : deriv parabola7 1 = 2 := by simpa using deriv_parabola7_eq 1
  rw [deriv2_parabola7_one, hd]
  have hrad : Real.sqrt (1 + (2 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  rw [hrad]
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  calc
    Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sqrt5_sq]

private lemma inv_curvature_parabola7_one :
    1 / curvatureGraph7 parabola7 1 = 5 * Real.sqrt 5 / 2 := by
  rw [curvature_parabola7_one]
  field_simp [sqrt5_ne_zero]

private lemma radius_parabola7_one :
    osculatingRadius7 parabola7 1 = 5 * Real.sqrt 5 / 2 := by
  unfold osculatingRadius7
  exact inv_curvature_parabola7_one

private lemma center_parabola7_one :
    osculatingCenter7 parabola7 1 = ((-4 : ℝ), (7 / 2 : ℝ)) := by
  unfold osculatingCenter7 unitNormalGraph7
  rw [inv_curvature_parabola7_one]
  have hd : deriv parabola7 1 = 2 := by simpa using deriv_parabola7_eq 1
  rw [hd]
  have hrad : Real.sqrt (1 + (2 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  rw [hrad]
  have hc1 : (5 * Real.sqrt 5 / 2) * (-2 / Real.sqrt 5) = -5 := by
    field_simp [sqrt5_ne_zero]
  have hc2 : (5 * Real.sqrt 5 / 2) * (1 / Real.sqrt 5) = 5 / 2 := by
    field_simp [sqrt5_ne_zero]
  rw [hc1, hc2]
  norm_num [parabola7]

private lemma radius_sq_parabola7 :
    (5 * Real.sqrt 5 / 2 : ℝ) ^ 2 = 125 / 4 := by
  rw [div_pow, mul_pow, sqrt5_sq]
  norm_num

theorem p7 : p7_stmt := by
  unfold p7_stmt
  refine ⟨center_parabola7_one, radius_parabola7_one, ?_⟩
  intro p
  unfold OnCircle7
  rw [center_parabola7_one, radius_parabola7_one, radius_sq_parabola7]
  constructor
  · intro h
    simpa using h
  · intro h
    simpa using h

end

end awesome_exams.ma127.final.y2019_spring.p7
