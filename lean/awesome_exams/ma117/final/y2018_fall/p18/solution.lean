module

public import awesome_exams.ma117.final.y2018_fall.p18.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p18

open Filter
open scoped Topology

public section

theorem p18 : p18_stmt := by
  intro f hmul hf0 hdiff x
  have h0 : HasDerivAt f (deriv f 0) 0 := hdiff.hasDerivAt
  have hslope0 := h0.tendsto_slope_zero
  have hcomp : Tendsto (fun t : ℝ => f x * (t⁻¹ • (f (0 + t) - f 0)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (f x * deriv f 0)) :=
    Filter.Tendsto.const_mul (f x) hslope0
  have hfun : (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =
      fun t : ℝ => f x * (t⁻¹ • (f (0 + t) - f 0)) := by
    funext t
    rw [zero_add, hmul x t, hf0]
    simp only [smul_eq_mul]
    ring
  have hlim0 : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (f x * deriv f 0)) :=
    Tendsto.congr' (EventuallyEq.of_eq hfun.symm) hcomp
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0 * f x)) := by
    simpa [mul_comm] using hlim0
  exact hasDerivAt_iff_tendsto_slope_zero.mpr hlim

end

end awesome_exams.ma117.final.y2018_fall.p18
