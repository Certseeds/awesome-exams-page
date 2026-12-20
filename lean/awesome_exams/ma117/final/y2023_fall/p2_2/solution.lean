module

public import awesome_exams.ma117.final.y2023_fall.p2_2.statement
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p2_2

open Filter
open scoped Topology

public section

theorem p2_2 : p2_2_stmt := by
  constructor
  · intro t
    have hg : Tendsto (fun x : ℝ => x * (1 / x)) atTop (𝓝 (1 : ℝ)) := by
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
      rw [mul_one_div, div_self hx]
    have hlog := Real.tendsto_mul_log_one_add_of_tendsto hg
    have hlog3 : Tendsto (fun x : ℝ => (3 * t * x) * Real.log (1 + 1 / x))
        atTop (𝓝 (3 * t)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlog.const_mul (3 * t)
    have hexp_tend := hlog3.rexp
    have hev : (fun x : ℝ => Real.exp ((3 * t * x) * Real.log (1 + 1 / x))) =ᶠ[atTop]
        (fun x : ℝ => Real.rpow (1 + 1 / x) (3 * t * x)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 : 0 < 1 + 1 / x := by positivity
      have hrpow : Real.rpow (1 + 1 / x) (3 * t * x) =
          Real.exp (Real.log (1 + 1 / x) * (3 * t * x)) := by
        change (1 + 1 / x) ^ (3 * t * x) =
          Real.exp (Real.log (1 + 1 / x) * (3 * t * x))
        rw [Real.rpow_def_of_pos h1]
      rw [hrpow]
      congr 1
      ring
    have htend_rpow : Tendsto (fun x : ℝ => Real.rpow (1 + 1 / x) (3 * t * x))
        atTop (𝓝 (Real.exp (3 * t))) := hexp_tend.congr' hev
    have hmul := htend_rpow.const_mul t
    simpa [f2_2] using hmul
  · have hlin : HasDerivAt (fun t : ℝ => 3 * t) 3 (1 : ℝ) := by
      simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 3
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (3 * t))
        (Real.exp (3 * 1) * 3) (1 : ℝ) := by
      have h := (Real.hasDerivAt_exp (3 * 1)).comp (1 : ℝ) hlin
      simpa [Function.comp_def] using h
    have hprod : HasDerivAt (fun t : ℝ => t * Real.exp (3 * t))
        (1 * Real.exp (3 * 1) + 1 * (Real.exp (3 * 1) * 3)) (1 : ℝ) := by
      have h := (hasDerivAt_id' (1 : ℝ)).mul hexp
      convert h using 1
    have hval : 1 * Real.exp (3 * 1) + 1 * (Real.exp (3 * 1) * 3) = 4 * Real.exp 3 := by
      norm_num
      ring
    rw [← hval]
    unfold f2_2
    exact hprod

end

end awesome_exams.ma117.final.y2023_fall.p2_2
