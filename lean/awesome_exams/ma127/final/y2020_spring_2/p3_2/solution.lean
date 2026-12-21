module

public import awesome_exams.ma127.final.y2020_spring_2.p3_2.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_2

public section

private lemma hasDerivAt_log_sqrt_sq_add (t c : ℝ) (hc : 0 ≤ c) (hA : t ^ 2 + c ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + c))) (t / (t ^ 2 + c)) t := by
  have hA_nonneg : 0 ≤ t ^ 2 + c := add_nonneg (sq_nonneg t) hc
  have hA_pos : 0 < t ^ 2 + c := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * t) t := by
    have h0 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa using h0.add_const c
  have hsqrt_ne : Real.sqrt (t ^ 2 + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + c))
      (1 / (2 * Real.sqrt (t ^ 2 + c)) * (2 * t)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_sqrt hA) hsq
  have hlog : HasDerivAt (fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + c)))
      ((Real.sqrt (t ^ 2 + c))⁻¹ *
        (1 / (2 * Real.sqrt (t ^ 2 + c)) * (2 * t))) t :=
    HasDerivAt.comp t (Real.hasDerivAt_log hsqrt_ne) hsqrt
  have hsqA : (Real.sqrt (t ^ 2 + c)) ^ 2 = t ^ 2 + c := Real.sq_sqrt hA_nonneg
  convert hlog using 1
  field_simp [hsqrt_ne, hA]
  rw [hsqA]

private lemma hasDerivAt_arctan_left (x y : ℝ) (hxy : x ≠ y) (hA : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.arctan ((t + y) / (t - y))) (-y / (x ^ 2 + y ^ 2)) x := by
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnum : HasDerivAt (fun t : ℝ => t + y) (1 : ℝ) x := by
    simpa using (hasDerivAt_id x).add_const y
  have hden : HasDerivAt (fun t : ℝ => t - y) (1 : ℝ) x := by
    simpa using (hasDerivAt_id x).sub_const y
  have hB : HasDerivAt (fun t : ℝ => (t + y) / (t - y))
      ((1 * (x - y) - (x + y) * 1) / (x - y) ^ 2) x :=
    hnum.div hden hxy_ne
  have hcomp := HasDerivAt.comp x (Real.hasDerivAt_arctan ((x + y) / (x - y))) hB
  have hcomp' : HasDerivAt (fun t : ℝ => Real.arctan ((t + y) / (t - y)))
      (1 / (1 + ((x + y) / (x - y)) ^ 2) *
        ((1 * (x - y) - (x + y) * 1) / (x - y) ^ 2)) x := by
    simpa only [Function.comp_def] using hcomp
  convert hcomp' using 1
  have h1 : 1 + ((x + y) / (x - y)) ^ 2 = 2 * (x ^ 2 + y ^ 2) / (x - y) ^ 2 := by
    field_simp [hxy_ne]
    ring
  rw [h1]
  field_simp [hA, hxy_ne]
  ring

private lemma hasDerivAt_arctan_right (x y : ℝ) (hxy : x ≠ y) (hA : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.arctan ((x + s) / (x - s))) (x / (x ^ 2 + y ^ 2)) y := by
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnum : HasDerivAt (fun s : ℝ => x + s) (1 : ℝ) y := by
    simpa using (hasDerivAt_id' y).const_add x
  have hden : HasDerivAt (fun s : ℝ => x - s) (-1 : ℝ) y := by
    simpa using (hasDerivAt_id' y).const_sub x
  have hB : HasDerivAt (fun s : ℝ => (x + s) / (x - s))
      ((1 * (x - y) - (x + y) * (-1)) / (x - y) ^ 2) y :=
    hnum.div hden hxy_ne
  have hcomp := HasDerivAt.comp y (Real.hasDerivAt_arctan ((x + y) / (x - y))) hB
  have hcomp' : HasDerivAt (fun s : ℝ => Real.arctan ((x + s) / (x - s)))
      (1 / (1 + ((x + y) / (x - y)) ^ 2) *
        ((1 * (x - y) - (x + y) * (-1)) / (x - y) ^ 2)) y := by
    simpa only [Function.comp_def] using hcomp
  convert hcomp' using 1
  have h1 : 1 + ((x + y) / (x - y)) ^ 2 = 2 * (x ^ 2 + y ^ 2) / (x - y) ^ 2 := by
    field_simp [hxy_ne]
    ring
  rw [h1]
  field_simp [hA, hxy_ne]
  ring

theorem p3_2 : p3_2_stmt := by
  intro x y hxy hA dx dy
  have hpx : partialX3_2 x y = (x - y) / (x ^ 2 + y ^ 2) := by
    unfold partialX3_2 z3_2
    have h1 := hasDerivAt_log_sqrt_sq_add x (y ^ 2) (sq_nonneg y) hA
    have h2 := hasDerivAt_arctan_left x y hxy hA
    have hsum := h1.add h2
    have hfuneq : ((fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + y ^ 2))) +
        fun t : ℝ => Real.arctan ((t + y) / (t - y))) =
        fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + y ^ 2)) +
          Real.arctan ((t + y) / (t - y)) := by
      funext t
      rfl
    have hderiv : deriv (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + y ^ 2)) +
        Real.arctan ((t + y) / (t - y))) x =
        x / (x ^ 2 + y ^ 2) + -y / (x ^ 2 + y ^ 2) := by
      rw [← hfuneq]
      exact hsum.deriv
    rw [hderiv]
    ring
  have hpy : partialY3_2 x y = (x + y) / (x ^ 2 + y ^ 2) := by
    unfold partialY3_2 z3_2
    have hfun : (fun s : ℝ => Real.log (Real.sqrt (x ^ 2 + s ^ 2)) +
          Real.arctan ((x + s) / (x - s)))
        = fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + x ^ 2)) +
          Real.arctan ((x + s) / (x - s)) := by
      funext s
      rw [add_comm (x ^ 2) (s ^ 2)]
    rw [hfun]
    have hA' : y ^ 2 + x ^ 2 ≠ 0 := by simpa [add_comm] using hA
    have h1 := hasDerivAt_log_sqrt_sq_add y (x ^ 2) (sq_nonneg x) hA'
    have h1' : HasDerivAt (fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + x ^ 2)))
        (y / (x ^ 2 + y ^ 2)) y := by
      convert h1 using 1
      ring
    have h2 := hasDerivAt_arctan_right x y hxy hA
    have hsum := h1'.add h2
    have hfuneq : ((fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + x ^ 2))) +
        fun s : ℝ => Real.arctan ((x + s) / (x - s))) =
        fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + x ^ 2)) +
          Real.arctan ((x + s) / (x - s)) := by
      funext s
      rfl
    have hderiv : deriv (fun s : ℝ => Real.log (Real.sqrt (s ^ 2 + x ^ 2)) +
        Real.arctan ((x + s) / (x - s))) y =
        y / (x ^ 2 + y ^ 2) + x / (x ^ 2 + y ^ 2) := by
      rw [← hfuneq]
      exact hsum.deriv
    rw [hderiv]
    ring
  unfold dz3_2
  rw [hpx, hpy]
  field_simp [hA]

end

end awesome_exams.ma127.final.y2020_spring_2.p3_2
