module

public import awesome_exams.ma117.midterm.y2021_fall.p1_4.statement
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_4

open Filter Topology

public section

theorem p1_4 : p1_4_stmt := by
  intro f x hf
  have hslope := hf.hasDerivAt.tendsto_slope_zero
  have hsub : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x) - deriv f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f x - deriv f x)) :=
    hslope.sub_const (deriv f x)
  have hsub0 : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x) - deriv f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hsub
  have heq : (fun t : ℝ => t⁻¹ • (f (x + t) - f x) - deriv f x) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun dx : ℝ => (f (x + dx) - f x - deriv f x * dx) / dx := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [smul_eq_mul]
    field_simp
  exact Filter.Tendsto.congr' heq hsub0

end

end awesome_exams.ma117.midterm.y2021_fall.p1_4
