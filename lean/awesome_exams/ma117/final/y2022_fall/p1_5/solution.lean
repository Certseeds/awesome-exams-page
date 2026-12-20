module

public import awesome_exams.ma117.final.y2022_fall.p1_5.statement
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

open MeasureTheory Filter
open scoped Topology

public section

private lemma F1_5_one_of_ne_zero (x : ℝ) (hx : x ≠ 0) :
    F1_5 (fun _ : ℝ => (1 : ℝ)) x = 1 := by
  unfold F1_5
  simp only [hx, ite_false]
  have hint : (∫ t in (0 : ℝ)..x, (1 : ℝ)) = x := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hint, div_self hx]

private lemma F1_5_zero :
    F1_5 (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x
  unfold F1_5
  split_ifs with hx
  · rfl
  · simp

private lemma not_continuousAt_F1_5_one :
    ¬ ContinuousAt (F1_5 (fun _ : ℝ => (1 : ℝ))) 0 := by
  intro hc
  have ht0 : Tendsto (F1_5 (fun _ : ℝ => (1 : ℝ))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)} : Set ℝ)ᶜ))
    simpa [F1_5] using h
  have ht1 : Tendsto (F1_5 (fun _ : ℝ => (1 : ℝ))) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hev : (F1_5 (fun _ : ℝ => (1 : ℝ))) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact F1_5_one_of_ne_zero x (by simpa using hx)
    exact tendsto_const_nhds.congr' hev.symm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht0 ht1
  norm_num at h01

private lemma not_differentiableAt_F1_5_one :
    ¬ DifferentiableAt ℝ (F1_5 (fun _ : ℝ => (1 : ℝ))) 0 := by
  intro hd
  exact not_continuousAt_F1_5_one hd.continuousAt

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  intro a b ha hb
  have hcont_one : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo a b) :=
    continuous_const.continuousOn
  have hcont_zero : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioo a b) :=
    continuous_const.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => (1 : ℝ), hcont_one, ?_⟩
    intro hA
    exact not_differentiableAt_F1_5_one (hA.1 0 hmem0)
  · refine ⟨fun _ => (1 : ℝ), hcont_one, ?_⟩
    intro hB
    exact not_differentiableAt_F1_5_one (hB.1 0 hmem0)
  · refine ⟨fun _ => (0 : ℝ), hcont_zero, ?_⟩
    intro hC
    have hall : ∀ x ∈ Set.Ioo a b,
        DifferentiableAt ℝ (F1_5 (fun _ : ℝ => (0 : ℝ))) x := by
      intro x _
      rw [F1_5_zero]
      exact (hasDerivAt_const x (0 : ℝ)).differentiableAt
    exact hC.1 hall

end

end awesome_exams.ma117.final.y2022_fall.p1_5
