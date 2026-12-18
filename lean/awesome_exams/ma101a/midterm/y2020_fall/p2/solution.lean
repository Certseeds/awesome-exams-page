module

public import awesome_exams.ma101a.midterm.y2020_fall.p2.statement
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p2

public section

private lemma hasDerivAt_abs_cube (t : ℝ) :
    HasDerivAt (fun u : ℝ => |u| ^ 3) (3 * t * |t|) t := by
  have h := hasDerivAt_abs_rpow t (p := 3) (by norm_num)
  have hfun : (fun u : ℝ => |u| ^ 3) = (fun u : ℝ => |u| ^ (3 : ℝ)) := by
    ext u
    exact (Real.rpow_natCast |u| 3).symm
  rw [hfun]
  convert h using 1
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  ring

theorem p2_1 : p2_1_stmt := by
  intro x hx hx1
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog : Real.log x ≠ 0 := by
    intro h
    exact hx1 (Real.eq_one_of_pos_of_log_eq_zero hx h)
  unfold f2_1
  have h := (hasDerivAt_const x (Real.log 2)).div (Real.hasDerivAt_log hx0) hlog
  have hd : deriv (fun y : ℝ => Real.log 2 / Real.log y) x =
      (0 * Real.log x - Real.log 2 * x⁻¹) / (Real.log x) ^ 2 := h.deriv
  rw [hd]
  rw [zero_mul, zero_sub, inv_eq_one_div]
  field_simp [hlog, hx0]

theorem p2_2 : p2_2_stmt := by
  intro x _
  unfold f2_2
  simp

theorem p2_3 : p2_3_stmt := by
  intro x
  have hsin : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
  have hcube := hasDerivAt_abs_cube (Real.sin x)
  have h : HasDerivAt (fun y : ℝ => |Real.sin y| ^ 3)
      (3 * Real.sin x * |Real.sin x| * Real.cos x) x := by
    simpa [Function.comp_def, mul_assoc] using hcube.comp x hsin
  unfold f2_3
  exact h.deriv

theorem p2 : p2_stmt := ⟨p2_1, p2_2, p2_3⟩

end

end awesome_exams.ma101a.midterm.y2020_fall.p2
