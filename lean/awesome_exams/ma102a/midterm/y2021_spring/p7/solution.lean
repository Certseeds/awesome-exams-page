module

public import awesome_exams.ma102a.midterm.y2021_spring.p7.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p7

open Filter Topology

public section

theorem p7_1 : p7_1_stmt := by
  intro a ha
  have hK : IsCompact (Metric.closedBall (0 : ℝ × ℝ) (Real.sqrt a)) := isCompact_closedBall _ _
  have hf : Continuous f := Real.continuous_sin.comp (continuous_fst.mul continuous_snd)
  have huc : UniformContinuousOn f (Metric.closedBall (0 : ℝ × ℝ) (Real.sqrt a)) :=
    hK.uniformContinuousOn_of_continuous hf.continuousOn
  apply huc.mono
  intro p hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hp' : p.1 ^ 2 + p.2 ^ 2 < a := hp
  have h1 : p.1 ^ 2 ≤ a := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ a := by nlinarith [sq_nonneg p.1]
  have h3 : |p.1| ≤ Real.sqrt a := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a]
  have h4 : |p.2| ≤ Real.sqrt a := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a]
  simpa using max_le h3 h4

theorem p7_2 : p7_2_stmt := by
  change ¬ UniformContinuous f
  rw [Metric.uniformContinuous_iff]
  push Not
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / 2 / δ)
  have hpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt hpos
  refine ⟨((n : ℝ), Real.pi / (2 * n)), ((n : ℝ), 0), ?_, ?_⟩
  · have hdist : dist ((n : ℝ), Real.pi / (2 * n)) ((n : ℝ), 0) = Real.pi / (2 * n) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
      have hpos' : (0 : ℝ) < Real.pi / (2 * n) :=
        div_pos Real.pi_pos (mul_pos two_pos hpos)
      rw [abs_of_pos hpos']
      exact max_eq_right hpos'.le
    rw [hdist]
    rw [div_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * δ)] at hn
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * n)]
    nlinarith
  · have hfp : f ((n : ℝ), Real.pi / (2 * n)) = 1 := by
      simp only [f]
      have harg : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
        field_simp
      rw [harg, Real.sin_pi_div_two]
    have hfq : f ((n : ℝ), 0) = 0 := by simp [f]
    rw [Real.dist_eq, hfp, hfq]
    norm_num

theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma102a.midterm.y2021_spring.p7
