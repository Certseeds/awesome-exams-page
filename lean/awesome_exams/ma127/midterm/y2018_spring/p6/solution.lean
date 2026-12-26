module

public import awesome_exams.ma127.midterm.y2018_spring.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p6

open Filter
open scoped Topology

@[expose] public section

private lemma bound6 (p : ℝ × ℝ) :
    |p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)| ≤ |p.2| := by
  by_cases h : p.1 ^ 2 + p.2 ^ 2 = 0
  · have hy2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2, h]
    have hy : p.2 = 0 := sq_eq_zero_iff.mp hy2
    simp [hy]
  · have hnonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm h)
    have hle : p.1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg p.1), abs_of_pos hpos]
    rw [div_le_iff₀ hpos]
    nlinarith [abs_nonneg p.2, hle]

theorem p6 : p6_stmt := by
  unfold p6_stmt
  have hmain : Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
      (𝓝[≠] (0, 0)) (𝓝 0) := by
    have hbound : ∀ p : ℝ × ℝ,
        ‖p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)‖ ≤ ‖p.2‖ := by
      intro p
      simp only [Real.norm_eq_abs]
      exact bound6 p
    have hlim : Tendsto (fun p : ℝ × ℝ => ‖p.2‖) (𝓝[≠] (0, 0)) (𝓝 0) := by
      have h : Tendsto (fun p : ℝ × ℝ => ‖p.2‖) (𝓝 (0, 0)) (𝓝 0) := by
        have hcont : Continuous (fun p : ℝ × ℝ => ‖p.2‖) :=
          continuous_norm.comp continuous_snd
        simpa using hcont.tendsto (0, 0)
      exact h.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hbound hlim
  exact hmain

end

end awesome_exams.ma127.midterm.y2018_spring.p6
