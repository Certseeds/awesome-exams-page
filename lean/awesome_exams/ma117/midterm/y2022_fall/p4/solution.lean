module

public import awesome_exams.ma117.midterm.y2022_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p4

open Filter Topology MeasureTheory

public section

private lemma subst_integral :
    (∫ x in (0 : ℝ)..1, (1 + x) ^ 2 * (1 - x) ^ 5) =
      ∫ u in (0 : ℝ)..1, (2 - u) ^ 2 * u ^ 5 := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => (2 - u) ^ 2 * u ^ 5) (a := (0 : ℝ)) (b := 1) (d := 1)
  have hfun : (fun x : ℝ => (2 - (1 - x)) ^ 2 * (1 - x) ^ 5) =
      fun x : ℝ => (1 + x) ^ 2 * (1 - x) ^ 5 := by
    funext x
    ring
  rw [hfun] at h
  norm_num at h
  exact h

private lemma antideriv_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ => (2 / 3 : ℝ) * v ^ 6 - (4 / 7 : ℝ) * v ^ 7 +
        (1 / 8 : ℝ) * v ^ 8) (4 * u ^ 5 - 4 * u ^ 6 + u ^ 7) u := by
  have h1 : HasDerivAt (fun v : ℝ => (2 / 3 : ℝ) * v ^ 6) (4 * u ^ 5) u := by
    have h := (hasDerivAt_pow 6 u).const_mul (2 / 3 : ℝ)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun v : ℝ => (4 / 7 : ℝ) * v ^ 7) (4 * u ^ 6) u := by
    have h := (hasDerivAt_pow 7 u).const_mul (4 / 7 : ℝ)
    convert h using 1
    ring
  have h3 : HasDerivAt (fun v : ℝ => (1 / 8 : ℝ) * v ^ 8) (u ^ 7) u := by
    have h := (hasDerivAt_pow 8 u).const_mul (1 / 8 : ℝ)
    convert h using 1
    ring
  convert (h1.sub h2).add h3 using 1

theorem p4 : p4_stmt := by
  unfold p4_stmt
  rw [subst_integral]
  have hcongr : (∫ u in (0 : ℝ)..1, (2 - u) ^ 2 * u ^ 5) =
      ∫ u in (0 : ℝ)..1, (4 * u ^ 5 - 4 * u ^ 6 + u ^ 7) := by
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [hcongr]
  have hint : IntervalIntegrable (fun u : ℝ => 4 * u ^ 5 - 4 * u ^ 6 + u ^ 7)
      volume (0 : ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => (2 / 3 : ℝ) * v ^ 6 - (4 / 7 : ℝ) * v ^ 7 + (1 / 8 : ℝ) * v ^ 8)
    (f' := fun u : ℝ => 4 * u ^ 5 - 4 * u ^ 6 + u ^ 7)
    (fun u _ => antideriv_deriv u) hint]
  norm_num

end

end awesome_exams.ma117.midterm.y2022_fall.p4
