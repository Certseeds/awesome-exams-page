module

public import awesome_exams.ma127.final.y2022_spring.p1_3.statement
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p1_3

open scoped Topology

public section

private noncomputable def counterexample13 (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2

private lemma counterexample13_unbounded :
    ¬ (∃ U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), Bornology.IsBounded (counterexample13 '' U)) := by
  rintro ⟨U, hU, hbd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C, hC⟩ := hbd.subset_closedBall (0 : ℝ)
  set M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hMC : C ≤ M := le_max_left C 1
  have hMpos : 0 < M := by linarith
  set t : ℝ := min (ε / 2) (1 / (4 * M))
  have htpos : 0 < t := by
    apply lt_min
    · linarith
    · positivity
  have ht_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_M : t ≤ 1 / (4 * M) := min_le_right _ _
  have hp_ball : (t, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos htpos, max_self]
    exact ht_eps
  have hp_U : (t, t) ∈ U := hball hp_ball
  have hdist : dist (counterexample13 (t, t)) 0 ≤ C := hC ⟨(t, t), hp_U, rfl⟩
  have hf_val : counterexample13 (t, t) = 1 / (4 * t ^ 2) := by
    unfold counterexample13
    have ht0 : t ≠ 0 := ne_of_gt htpos
    field_simp [ht0]
    ring
  have hf_le : 1 / (4 * t ^ 2) ≤ C := by
    rw [hf_val, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    exact hdist
  have h4Mt : 4 * M * t ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp ht_M
    linarith
  have hle1 : 1 ≤ 4 * t ^ 2 * C := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ 2)).mp hf_le
    linarith
  have ht_le_quarter : t ≤ 1 / 4 := by
    nlinarith
  nlinarith

theorem p1_3 : p1_3_stmt := by
  constructor
  · intro f x0 y0 hx hy
    unfold partialDerivExistsX at hx
    unfold partialDerivExistsY at hy
    exact ⟨hx.continuousAt, hy.continuousAt⟩
  · refine ⟨counterexample13, ((0 : ℝ), (0 : ℝ)), ?_, ?_, counterexample13_unbounded, ?_⟩
    · unfold partialDerivExistsX
      have hfun : (fun x : ℝ => counterexample13 (x, (0 : ℝ))) = fun _ : ℝ => (0 : ℝ) := by
        funext x
        simp [counterexample13]
      rw [hfun]
      exact differentiableAt_const (0 : ℝ)
    · unfold partialDerivExistsY
      have hfun : (fun y : ℝ => counterexample13 ((0 : ℝ), y)) = fun _ : ℝ => (0 : ℝ) := by
        funext y
        simp [counterexample13]
      rw [hfun]
      exact differentiableAt_const (0 : ℝ)
    · intro hcont
      have hmem : counterexample13 ⁻¹' Metric.ball (counterexample13 (0, 0)) 1 ∈
          𝓝 ((0 : ℝ), (0 : ℝ)) :=
        hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
      exact counterexample13_unbounded
        ⟨_, hmem, Metric.isBounded_ball.subset (Set.image_preimage_subset _ _)⟩

end

end awesome_exams.ma127.final.y2022_spring.p1_3
