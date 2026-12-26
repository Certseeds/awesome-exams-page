module

public import awesome_exams.ma127.midterm.y2018_spring.p4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p4

open MeasureTheory

@[expose] public section

private noncomputable def antideriv4 (t : ℝ) : ℝ :=
  t * Real.sqrt (1 + t ^ 2) + Real.log (t + Real.sqrt (1 + t ^ 2))

private lemma arg4_pos (t : ℝ) : 0 < t + Real.sqrt (1 + t ^ 2) := by
  have hsq : (-t) ^ 2 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hlt : -t < Real.sqrt (1 + t ^ 2) := (Real.sq_lt (x := -t) (y := 1 + t ^ 2)).mp hsq |>.2
  linarith

private lemma sqrt4_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
  have hpos : 0 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hinner : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_add 1
    convert h using 1
    ring
  have houter : HasDerivAt (fun s : ℝ => Real.sqrt s)
      (1 / (2 * Real.sqrt (1 + t ^ 2))) (1 + t ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := houter.comp t hinner
  have hfun : (Real.sqrt ∘ fun s : ℝ => 1 + s ^ 2) =
      fun s : ℝ => Real.sqrt (1 + s ^ 2) := by
    funext s
    rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

private lemma antideriv4_hasDerivAt (t : ℝ) :
    HasDerivAt antideriv4 (2 * Real.sqrt (1 + t ^ 2)) t := by
  have hsqrt := sqrt4_hasDerivAt t
  have hA : HasDerivAt (fun s : ℝ => s * Real.sqrt (1 + s ^ 2))
      (1 * Real.sqrt (1 + t ^ 2) + t * (t / Real.sqrt (1 + t ^ 2))) t :=
    (hasDerivAt_id' t).fun_mul hsqrt
  have harg : HasDerivAt (fun s : ℝ => s + Real.sqrt (1 + s ^ 2))
      (1 + t / Real.sqrt (1 + t ^ 2)) t :=
    (hasDerivAt_id' t).fun_add hsqrt
  have hlog : HasDerivAt (Real.log ∘ fun s : ℝ => s + Real.sqrt (1 + s ^ 2))
      ((t + Real.sqrt (1 + t ^ 2))⁻¹ * (1 + t / Real.sqrt (1 + t ^ 2))) t :=
    (Real.hasDerivAt_log (arg4_pos t).ne').comp t harg
  have hsum := hA.fun_add hlog
  have hfun : antideriv4 = fun s : ℝ =>
      s * Real.sqrt (1 + s ^ 2) + (Real.log ∘ fun s : ℝ => s + Real.sqrt (1 + s ^ 2)) s := by
    funext s
    rfl
  rw [hfun]
  convert hsum using 1
  set a := Real.sqrt (1 + t ^ 2) with ha
  have hpos : 0 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have ha2 : a ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have ha0 : a ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have harg0 : t + a ≠ 0 := (arg4_pos t).ne'
  have h1 : (1 + t / a) * (t + a)⁻¹ = 1 / a := by
    rw [← div_eq_mul_inv]
    field_simp [ha0, harg0]
    ring
  have hval : 1 * a + t * (t / a) + (t + a)⁻¹ * (1 + t / a) = 2 * a := by
    calc
      1 * a + t * (t / a) + (t + a)⁻¹ * (1 + t / a)
          = a + t * (t / a) + (1 + t / a) * (t + a)⁻¹ := by ring
      _ = a + t * (t / a) + 1 / a := by rw [h1]
      _ = 2 * a := by
        field_simp [ha0]
        nlinarith [ha2]
  linarith [hval]

private lemma antideriv4_zero : antideriv4 0 = 0 := by
  norm_num [antideriv4]

private lemma antideriv4_one :
    antideriv4 1 = Real.sqrt 2 + Real.log (1 + Real.sqrt 2) := by
  norm_num [antideriv4]

theorem p4 : p4_stmt := by
  unfold p4_stmt
  have hcont : IntervalIntegrable (fun t : ℝ => 2 * Real.sqrt (1 + t ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := antideriv4) (f' := fun t : ℝ => 2 * Real.sqrt (1 + t ^ 2))
    (fun t _ => antideriv4_hasDerivAt t) hcont]
  rw [antideriv4_one, antideriv4_zero, sub_zero]

end

end awesome_exams.ma127.midterm.y2018_spring.p4
