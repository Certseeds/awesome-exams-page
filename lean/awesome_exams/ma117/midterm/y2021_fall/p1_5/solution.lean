module

public import awesome_exams.ma117.midterm.y2021_fall.p1_5.statement
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_5

open Filter Topology

public section

theorem p1_5 : p1_5_stmt := by
  intro g hg
  let f : ℝ → ℝ := fun x => |x| * g x
  have hf0 : f 0 = 0 := by simp [f]
  have hslope : Tendsto (slope f 0) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) :=
    hg.hasDerivAt.tendsto_slope
  refine ⟨deriv f 0, ?_, ?_⟩
  · -- right-hand limit
    have hR : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv f 0)) :=
      hslope.mono_left (nhdsGT_le_nhdsNE 0)
    have heq : (fun x : ℝ => g x) =ᶠ[𝓝[>] (0 : ℝ)] slope f 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      rw [slope_def_field, hf0]
      have hfx : f x = x * g x := by simp [f, abs_of_pos hx0]
      rw [hfx]
      field_simp [ne_of_gt hx0]
      ring
    exact Filter.Tendsto.congr' heq.symm hR
  · -- left-hand limit
    have hL : Tendsto (slope f 0) (𝓝[<] (0 : ℝ)) (𝓝 (deriv f 0)) :=
      hslope.mono_left (nhdsLT_le_nhdsNE 0)
    have heq : (fun x : ℝ => -g x) =ᶠ[𝓝[<] (0 : ℝ)] slope f 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x < 0 := hx
      rw [slope_def_field, hf0]
      have hfx : f x = -x * g x := by simp [f, abs_of_neg hx0]
      rw [hfx]
      field_simp [ne_of_lt hx0]
      ring
    have hneg : Tendsto (fun x : ℝ => -g x) (𝓝[<] (0 : ℝ)) (𝓝 (deriv f 0)) :=
      Filter.Tendsto.congr' heq.symm hL
    simpa using hneg.neg

end

end awesome_exams.ma117.midterm.y2021_fall.p1_5
