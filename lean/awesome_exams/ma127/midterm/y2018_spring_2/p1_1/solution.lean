module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_1.statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_1

open Filter
open scoped Topology

@[expose] public section

private lemma tendsto_partial_of_summable_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl
  have hdiff := hshift.sub hl
  have hfun : (fun n : ℕ => f n) =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  change Tendsto (fun n : ℕ => f n) atTop (𝓝 (0 : ℝ))
  rw [hfun]
  simpa using hdiff

private lemma term11_eq_ratio (n : ℕ) :
    term11 n = ((1 / 2 : ℝ) ^ (n + 1) + 1) / ((3 / 4 : ℝ) ^ (n + 1) + 1) := by
  unfold term11
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  have h3 : (3 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h2, h3]
  field_simp [h4]

private lemma term11_tendsto_one : Tendsto term11 atTop (𝓝 (1 : ℝ)) := by
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (tendsto_add_atTop_iff_nat 1).mpr h0
  have hthree : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (tendsto_add_atTop_iff_nat 1).mpr h0
  have hnum : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) + 1) atTop (𝓝 1) := by
    simpa using hhalf.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hden : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1) + 1) atTop (𝓝 1) := by
    simpa using hthree.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot : Tendsto (fun n : ℕ =>
      ((1 / 2 : ℝ) ^ (n + 1) + 1) / ((3 / 4 : ℝ) ^ (n + 1) + 1)) atTop (𝓝 1) := by
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    have hfun2 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) + 1) /
        (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1) + 1) =
        fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1) + 1) / ((3 / 4 : ℝ) ^ (n + 1) + 1) := rfl
    have hlim : (1 : ℝ) / 1 = 1 := by norm_num
    rw [hfun2, hlim] at h
    exact h
  have hfun : term11 = fun n : ℕ =>
      ((1 / 2 : ℝ) ^ (n + 1) + 1) / ((3 / 4 : ℝ) ^ (n + 1) + 1) := by
    funext n
    exact term11_eq_ratio n
  rw [hfun]
  exact hquot

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt series11
  intro hs
  have hzero := tendsto_terms_zero_of_conditional hs
  have h1 := term11_tendsto_one
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hzero
  norm_num at h10

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_1
