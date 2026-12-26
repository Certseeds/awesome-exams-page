module

public import awesome_exams.ma117.midterm.y2021_fall.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_3

open Filter Topology

public section

theorem p1_3 : p1_3_stmt := by
  intro f hcont hlim
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hmul : Tendsto (fun x : ℝ => x * (f x / x)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have := hx.mul hlim
    simpa using this
  have heq : (fun x : ℝ => x * (f x / x)) =ᶠ[𝓝[≠] (0 : ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin] with x hxne
    have hx0 : x ≠ 0 := hxne
    field_simp
  have hftend : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    Filter.Tendsto.congr' heq hmul
  have hf0 : f 0 = 0 := by
    have h1 : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 (f 0)) :=
      hcont.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 hftend
  refine ⟨hf0, ?_⟩
  have hslope : Tendsto (slope f 0) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have heq' : (fun x => f x / x) =ᶠ[𝓝[≠] (0 : ℝ)] slope f 0 := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [slope_def_field, hf0]
      simp
    exact Filter.Tendsto.congr' heq' hlim
  exact (hasDerivAt_iff_tendsto_slope.mpr hslope).deriv

end

end awesome_exams.ma117.midterm.y2021_fall.p1_3
