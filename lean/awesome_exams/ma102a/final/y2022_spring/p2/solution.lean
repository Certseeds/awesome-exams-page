module

public import awesome_exams.ma102a.final.y2022_spring.p2.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p2

open Filter
open scoped Topology

public section

/-! # 第 2 题解答 -/

lemma p2_1_proof : p2_1_stmt := by
  intro hcont
  have hpair : ContinuousAt (fun t : ℝ => (t, t)) 0 :=
    (continuous_id.prodMk continuous_id).continuousAt
  have hval0 : f2 0 0 = 0 := by norm_num [f2]
  have hcomp_t : Tendsto (fun t : ℝ => f2 t t) (𝓝 (0 : ℝ)) (𝓝 (f2 0 0)) := by
    have h := hcont.tendsto.comp hpair.tendsto
    simpa [Function.comp_def] using h
  have ht0 : Tendsto (fun t : ℝ => f2 t t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hle : (𝓝[≠] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
    have h := hcomp_t.mono_left hle
    simpa [hval0] using h
  have ht5 : Tendsto (fun t : ℝ => f2 t t) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 5 : ℝ)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    simp only [f2, htne, and_false, ite_false]
    field_simp [htne]
    ring
  have hu := tendsto_nhds_unique ht5 ht0
  norm_num at hu

lemma p2_2_proof : p2_2_stmt := by
  constructor
  · have hfun : (fun t : ℝ => f2 t 0) = fun _ : ℝ => (0 : ℝ) := by
      ext t; simp [f2]
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hfun : (fun s : ℝ => f2 0 s) = fun _ : ℝ => (0 : ℝ) := by
      ext s; simp [f2]
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem p2_1 : p2_1_stmt := p2_1_proof

theorem p2_2 : p2_2_stmt := p2_2_proof

theorem p2 : p2_stmt := ⟨p2_1, p2_2⟩

end

end awesome_exams.ma102a.final.y2022_spring.p2
