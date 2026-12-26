module

public import awesome_exams.ma127.midterm.y2025_spring.p1_4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_4

@[expose] public section

open Filter
open scoped Topology

private lemma conditional_tendsto_partial (f : ℕ → ℝ)
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
  rcases hf with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  unfold HasSum at hL
  rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hL
  exact hL

private lemma tendsto_zero_of_summable_conditional (f : ℕ → ℝ)
    (hf : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := conditional_tendsto_partial f hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 L) := by
    have := hL.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hdiff : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
    have := hshift.sub hL
    simpa using this
  have heq : (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) = fun n => f n := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rwa [heq] at hdiff

theorem p1_4 : p1_4_stmt := by
  intro a hsum
  have hterm := tendsto_zero_of_summable_conditional (fun n : ℕ => a n * (-3 : ℝ) ^ n) hsum
  have hev : ∀ᶠ n in atTop, ‖a n * (-3 : ℝ) ^ n‖ < 1 := by
    have := (Metric.tendsto_nhds.mp hterm) 1 one_pos
    simpa [Real.dist_eq] using this
  have hbound : ∀ᶠ n in atTop, ‖a n‖ ≤ ((1 : ℝ) / 3) ^ n := by
    filter_upwards [hev] with n hn
    have h3pos : (0 : ℝ) < 3 ^ n := by positivity
    have h3 : |(-3 : ℝ) ^ n| = 3 ^ n := by
      rw [abs_pow]
      norm_num
    rw [Real.norm_eq_abs, abs_mul, h3] at hn
    rw [Real.norm_eq_abs]
    have hval : ((1 : ℝ) / 3) ^ n = 1 / 3 ^ n := by
      rw [div_pow]
      norm_num
    rw [hval]
    exact le_of_lt ((lt_div_iff₀ h3pos).mpr hn)
  have hgeo : Summable (fun n : ℕ => ((1 : ℝ) / 3) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_norm_bounded_eventually_nat hgeo hbound

end

end awesome_exams.ma127.midterm.y2025_spring.p1_4
