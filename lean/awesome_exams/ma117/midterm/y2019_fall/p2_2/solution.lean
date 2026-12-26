module

public import awesome_exams.ma117.midterm.y2019_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_2

open Filter Topology

public section

private lemma cube_tendsto_punctured :
    Tendsto (fun h : ℝ => h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).pow 3 |>.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact pow_ne_zero 3 hh

/-- 第 2-2 题证明：极限等于 `-deriv f 0`。 -/
theorem p2_2 : p2_2_stmt := by
  intro f hf h0
  have h1 : Tendsto (fun x : ℝ => f x / x) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    have hs := hf.hasDerivAt.tendsto_slope
    apply Filter.Tendsto.congr _ hs
    intro x
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have h2 : Tendsto (fun x : ℝ => f (x ^ 3) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    have hc := h1.comp cube_tendsto_punctured
    simpa only [Function.comp_def] using hc
  have hlim := h1.sub (h2.const_mul (2 : ℝ))
  have hlim' : Tendsto (fun x : ℝ => f x / x - 2 * (f (x ^ 3) / x ^ 3))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(deriv f 0))) := by
    have heqL : deriv f 0 - 2 * deriv f 0 = -(deriv f 0) := by ring
    rw [← heqL]
    exact hlim
  apply Filter.Tendsto.congr' _ hlim'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  field_simp

end

end awesome_exams.ma117.midterm.y2019_fall.p2_2
