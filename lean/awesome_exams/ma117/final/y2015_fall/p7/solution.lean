module

public import awesome_exams.ma117.final.y2015_fall.p7.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p7

open Filter
open scoped Topology

public section

theorem p7 : p7_stmt := by
  intro y x dy hrel hyd hxy
  have hrel_ne : ∀ᶠ t in 𝓝 x, t ≠ 0 := hrel.mono fun t ht => ht.1
  have hrel_eq : ∀ᶠ t in 𝓝 x,
      Real.arctan (y t / t) = Real.log (Real.sqrt (t ^ 2 + (y t) ^ 2)) :=
    hrel.mono fun t ht => ht.2
  have hxne : x ≠ 0 := hrel_ne.self_of_nhds
  have hden_pos : 0 < x ^ 2 + (y x) ^ 2 := by
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    nlinarith [sq_nonneg (y x)]
  have hden_ne : x ^ 2 + (y x) ^ 2 ≠ 0 := ne_of_gt hden_pos
  -- derivative of the arctan side
  have hydiv : HasDerivAt (fun t : ℝ => y t / t) ((dy * x - y x * 1) / x ^ 2) x :=
    hyd.div (hasDerivAt_id x) hxne
  have hF_raw : HasDerivAt (fun t : ℝ => Real.arctan (y t / t))
      ((1 / (1 + (y x / x) ^ 2)) * ((dy * x - y x * 1) / x ^ 2)) x := by
    simpa using hydiv.arctan
  have hF_der : HasDerivAt (fun t : ℝ => Real.arctan (y t / t))
      ((x * dy - y x) / (x ^ 2 + (y x) ^ 2)) x := by
    refine hF_raw.congr_deriv ?_
    field_simp [hxne, hden_ne]
  -- derivative of the log-sqrt side
  have hH_der : HasDerivAt (fun t : ℝ => t ^ 2 + (y t) ^ 2)
      (2 * x + 2 * (y x) * dy) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hy2 : HasDerivAt (fun t : ℝ => (y t) ^ 2) (2 * (y x) * dy) x := by
      have h := hyd.pow 2
      convert h using 1
      norm_num
    have h := hsq.add hy2
    convert h using 1
  have hsqrt_der : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + (y t) ^ 2))
      ((2 * x + 2 * (y x) * dy) / (2 * Real.sqrt (x ^ 2 + (y x) ^ 2))) x :=
    hH_der.sqrt hden_ne
  have hsqrt_ne : Real.sqrt (x ^ 2 + (y x) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden_pos)
  have hG_raw : HasDerivAt (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + (y t) ^ 2)))
      (((2 * x + 2 * (y x) * dy) / (2 * Real.sqrt (x ^ 2 + (y x) ^ 2))) /
        Real.sqrt (x ^ 2 + (y x) ^ 2)) x :=
    hsqrt_der.log hsqrt_ne
  have hG_der : HasDerivAt (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + (y t) ^ 2)))
      ((x + (y x) * dy) / (x ^ 2 + (y x) ^ 2)) x := by
    refine hG_raw.congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + (y x) ^ 2) ^ 2 = x ^ 2 + (y x) ^ 2 :=
      Real.sq_sqrt (le_of_lt hden_pos)
    field_simp [hsqrt_ne, hden_ne]
    rw [hsq]
  have hFG : (fun t : ℝ => Real.arctan (y t / t)) =ᶠ[𝓝 x]
      (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + (y t) ^ 2))) := hrel_eq
  have hderiv_eq : (x * dy - y x) / (x ^ 2 + (y x) ^ 2) =
      (x + (y x) * dy) / (x ^ 2 + (y x) ^ 2) :=
    hF_der.unique (hG_der.congr_of_eventuallyEq hFG)
  field_simp [hden_ne] at hderiv_eq
  have hrearr : (x - y x) * dy = x + y x := by
    ring_nf at hderiv_eq ⊢
    nlinarith [hderiv_eq]
  have hsub_ne : x - y x ≠ 0 := sub_ne_zero.mpr hxy
  rw [eq_div_iff hsub_ne]
  rw [mul_comm]
  exact hrearr

end

end awesome_exams.ma117.final.y2015_fall.p7
