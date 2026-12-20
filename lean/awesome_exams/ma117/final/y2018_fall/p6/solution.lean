module

public import awesome_exams.ma117.final.y2018_fall.p6.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p6

open Filter
open scoped Topology

public section

private lemma cos_one_pos : 0 < Real.cos 1 := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three, Real.pi_pos]

private lemma cos_one_ne_zero : Real.cos 1 ≠ 0 := cos_one_pos.ne'

private lemma cos_one_lt_one : Real.cos 1 < 1 := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1)
    (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)

private lemma denom_ne_zero : 1 - 1 / Real.cos 1 ≠ 0 := by
  intro h
  have h1 : 1 / Real.cos 1 = 1 := by linarith
  have h2 : Real.cos 1 = 1 := by
    field_simp [cos_one_ne_zero] at h1
    linarith
  linarith [cos_one_lt_one]

theorem p6_1 : p6_1_stmt := by
  have hcont : ContinuousAt g1 1 := by
    unfold g1
    refine ContinuousAt.div ?_ ?_ denom_ne_zero
    · fun_prop
    · refine continuousAt_const.sub ?_
      exact continuousAt_const.div Real.continuous_cos.continuousAt cos_one_ne_zero
  have h : Tendsto g1 (𝓝[≠] (1 : ℝ)) (𝓝 (g1 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa [p6_1_stmt, g1, one_div] using h

private lemma tendsto_log_div_sub_one :
    Tendsto (fun x : ℝ => Real.log x / (x - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hlog : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
  have hslope := hlog.tendsto_slope
  refine Tendsto.congr' ?_ hslope
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  simp [Real.log_one]

theorem p6_2 : p6_2_stmt := by
  have hq := tendsto_log_div_sub_one
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[≠] (1 : ℝ)) (𝓝 (-1 : ℝ)) := by
    have : (fun x : ℝ => -x) = fun x : ℝ => (-1 : ℝ) * x := by ext x; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := (-1 : ℝ)) |>.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hprod := hneg.mul hq
  have hprod_norm : Tendsto (fun x : ℝ => (-x) * (Real.log x / (x - 1)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (-1 : ℝ)) := by
    simpa using hprod
  have hprod' : Tendsto (fun x : ℝ => x * Real.log x / (1 - x))
      (𝓝[≠] (1 : ℝ)) (𝓝 (-1 : ℝ)) := by
    refine Tendsto.congr' ?_ hprod_norm
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 1 := hx
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx0
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx0)
    field_simp
    ring
  have hexp : Tendsto (fun x : ℝ => Real.exp (x * Real.log x / (1 - x)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (Real.exp (-1))) :=
    (Real.continuous_exp.tendsto (-1 : ℝ)).comp hprod'
  refine Tendsto.congr' ?_ hexp
  have hpos_ev : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 0 < x := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
    exact eventually_nhdsWithin_of_eventually_nhds hmem
  filter_upwards [hpos_ev] with x hx
  unfold g2
  have heq : x * Real.log x / (1 - x) = Real.log x * (x / (1 - x)) := by ring
  rw [heq]
  exact (Real.rpow_def_of_pos hx (x / (1 - x))).symm

theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma117.final.y2018_fall.p6
