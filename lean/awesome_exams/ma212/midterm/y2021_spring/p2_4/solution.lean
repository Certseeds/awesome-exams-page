module

public import awesome_exams.ma212.midterm.y2021_spring.p2_4.statement
import Mathlib.Probability.CDF
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_4

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

@[expose] public section

private lemma cdf_tendsto_one {F : ℝ → ℝ} (hF : IsCDF24 F) :
    Tendsto F atTop (𝓝 (1 : ℝ)) := by
  rcases hF with ⟨μ, hμ, hFeq⟩
  haveI := hμ
  have hcdf := tendsto_cdf_atTop (μ := μ)
  refine hcdf.congr' ?_
  filter_upwards with x
  rw [hFeq x, cdf_eq_real]

theorem p2_4 : p2_4_stmt := by
  intro F1 F2 a b ha hb hF1 hF2 hG
  have hlim1 := cdf_tendsto_one hF1
  have hlim2 := cdf_tendsto_one hF2
  have hlimG := cdf_tendsto_one hG
  have hlim1a : Tendsto (fun x : ℝ => a * F1 x) atTop (𝓝 (a * 1)) :=
    tendsto_const_nhds.mul hlim1
  have hlim2b : Tendsto (fun x : ℝ => b * F2 x) atTop (𝓝 (b * 1)) :=
    tendsto_const_nhds.mul hlim2
  have hlimsum : Tendsto (fun x : ℝ => a * F1 x + b * F2 x) atTop
      (𝓝 (a * 1 + b * 1)) := hlim1a.add hlim2b
  have hlimG' : Tendsto (fun x : ℝ => a * F1 x + b * F2 x) atTop (𝓝 (1 : ℝ)) := hlimG
  have hval : (1 : ℝ) = a * 1 + b * 1 := tendsto_nhds_unique hlimG' hlimsum
  linarith

end

end awesome_exams.ma212.midterm.y2021_spring.p2_4
