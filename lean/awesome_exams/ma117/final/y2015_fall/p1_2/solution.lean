module

public import awesome_exams.ma117.final.y2015_fall.p1_2.statement

import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p1_2

open Filter
open scoped Topology

public section

private lemma step_not_continuousAt_zero {a b : ℝ} (hab : a ≠ b) :
    ¬ ContinuousAt (fun x : ℝ => if x < 0 then a else b) 0 := by
  intro h
  have ht : Tendsto (fun x : ℝ => if x < 0 then a else b) (𝓝 (0 : ℝ)) (𝓝 b) := by
    simpa using h.tendsto
  have hleft : Tendsto (fun x : ℝ => if x < 0 then a else b) (𝓝[<] (0 : ℝ)) (𝓝 b) :=
    ht.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun x : ℝ => if x < 0 then a else b) (𝓝[<] (0 : ℝ)) (𝓝 a) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [show x < 0 from hx]
  exact hab (tendsto_nhds_unique ha hleft)

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    let f : ℝ → ℝ := fun _ => 1
    let φ : ℝ → ℝ := fun x => if x < 0 then (0 : ℝ) else 1
    have hf_cont : Continuous f := continuous_const
    have hf_ne : ∀ x : ℝ, f x ≠ 0 := by intro x; simp [f]
    have hφ_disc : HasDiscontinuityPoint φ :=
      ⟨0, step_not_continuousAt_zero (by norm_num)⟩
    have hcomp : HasDiscontinuityPoint (fun x : ℝ => φ (f x)) :=
      h f φ hf_cont hf_ne hφ_disc
    rcases hcomp with ⟨x₀, hx₀⟩
    have hconst : (fun x : ℝ => φ (f x)) = fun _ : ℝ => (1 : ℝ) := by
      funext x
      simp [φ, f]
    rw [hconst] at hx₀
    exact hx₀ continuousAt_const
  · refine ⟨fun x => if x < 0 then (-1 : ℝ) else 1,
      ⟨0, step_not_continuousAt_zero (by norm_num)⟩, ?_⟩
    rintro ⟨x₀, hx₀⟩
    have hconst : (fun x : ℝ => (if x < 0 then (-1 : ℝ) else 1) ^ 2) = fun _ : ℝ => (1 : ℝ) := by
      funext x
      split_ifs <;> norm_num
    rw [hconst] at hx₀
    exact hx₀ continuousAt_const
  · refine ⟨fun _ => (1 : ℝ), fun x => if x < 0 then (0 : ℝ) else 1,
      continuous_const, fun _ => one_ne_zero,
      ⟨0, step_not_continuousAt_zero (by norm_num)⟩, ?_⟩
    rintro ⟨x₀, hx₀⟩
    exact hx₀ continuousAt_const
  · intro f φ hf_cont hf_ne hφ_disc
    by_contra hno
    rcases hφ_disc with ⟨x₀, hx₀⟩
    have hq_cont : ContinuousAt (fun x : ℝ => φ x / f x) x₀ := by
      by_contra hnot
      exact hno ⟨x₀, hnot⟩
    have hprod : ContinuousAt (fun x : ℝ => (φ x / f x) * f x) x₀ :=
      hq_cont.mul hf_cont.continuousAt
    have heq : (fun x : ℝ => (φ x / f x) * f x) = φ := by
      funext x
      exact div_mul_cancel₀ (φ x) (hf_ne x)
    rw [heq] at hprod
    exact hx₀ hprod

end

end awesome_exams.ma117.final.y2015_fall.p1_2
