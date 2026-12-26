module

public import awesome_exams.ma127.midterm.y2019_spring.p8.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p8

open Filter
open scoped Topology

@[expose] public section

private lemma f8_axis_zero (y : ℝ) :
    f8 (0, y) = Real.sin (y ^ 2) / y ^ 2 := by
  by_cases hy : y = 0
  · subst y
    simp [f8]
  · have hne : ((0 : ℝ), y) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      apply hy
      simpa using congrArg Prod.snd h
    simp [f8, hne]

private lemma tendsto_f8_axis_ne :
    Tendsto (fun y : ℝ => f8 (0, y)) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
  have hpow : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (continuousAt_pow (0 : ℝ) 2).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyne : y ≠ 0 := by simpa using hy
      change y ^ 2 ≠ 0
      exact pow_ne_zero 2 hyne
  have hsin : Tendsto (fun y : ℝ => Real.sin (y ^ 2) / y ^ 2) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hpow
  have hfun : (fun y : ℝ => f8 (0, y)) =
      fun y : ℝ => Real.sin (y ^ 2) / y ^ 2 := by
    funext y
    exact f8_axis_zero y
  rw [hfun]
  exact hsin

theorem p8 : p8_stmt := by
  unfold p8_stmt
  intro hcont
  have hpath : Tendsto (fun y : ℝ => ((0 : ℝ), y)) (𝓝 0)
      (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    Filter.Tendsto.prodMk_nhds tendsto_const_nhds tendsto_id
  have hpathNE : Tendsto (fun y : ℝ => ((0 : ℝ), y)) (𝓝[≠] 0)
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hpath.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyne : y ≠ 0 := by simpa using hy
      change (((0 : ℝ), y) : ℝ × ℝ) ≠ ((0 : ℝ), (0 : ℝ))
      intro h
      apply hyne
      simpa using congrArg Prod.snd h
  have hcontNE : Tendsto f8 (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (f8 (0, 0))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun y : ℝ => f8 (0, y)) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    have h := hcontNE.comp hpathNE
    simpa [Function.comp_def, f8] using h
  have hlim1 : Tendsto (fun y : ℝ => f8 (0, y)) (𝓝[≠] 0) (𝓝 (1 : ℝ)) :=
    tendsto_f8_axis_ne
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

end

end awesome_exams.ma127.midterm.y2019_spring.p8
