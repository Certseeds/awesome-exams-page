module

public import awesome_exams.ma127.final.y2023_spring.p1_3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p1_3

open Filter
open scoped Topology BigOperators

public section

private lemma summable_conditional_iff_tendsto {f : ℕ → ℝ} :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ A : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 A) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
    exact hA
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact hA

private lemma tendsto_terms_zero_of_summable_conditional {f : ℕ → ℝ}
    (h : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := (summable_conditional_iff_tendsto).1 h
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 A) :=
    hA.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
      (∑ i ∈ Finset.range n, f i)) atTop (𝓝 (A - A)) := h1.sub hA
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards with n
  rw [Finset.sum_range_succ]
  ring

private lemma summable_unconditional_of_pos {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => term13 a n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hg : Summable (fun n : ℕ => Real.exp ((-a) * ((n : ℝ) + 1))) := by
    refine Real.summable_exp_nat_mul_of_ge (c := -a) (by linarith)
      (f := fun n : ℕ => (n : ℝ) + 1) ?_
    intro i
    simp
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : a < (N : ℝ) := hN
  have hNa : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : a ≤ (n : ℝ) + 1 := by linarith
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hbase_nonneg : 0 ≤ 1 - a / ((n : ℝ) + 1) := by
    have hle : a / ((n : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr hn1
    linarith
  have hbase_le : 1 - a / ((n : ℝ) + 1) ≤ Real.exp (-(a / ((n : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(a / ((n : ℝ) + 1)))
    linarith
  have hpow : (1 - a / ((n : ℝ) + 1)) ^ ((n + 1) ^ 2) ≤
      (Real.exp (-(a / ((n : ℝ) + 1)))) ^ ((n + 1) ^ 2) :=
    pow_le_pow_left₀ hbase_nonneg hbase_le _
  have hexp : (Real.exp (-(a / ((n : ℝ) + 1)))) ^ ((n + 1) ^ 2) =
      Real.exp ((-a) * ((n : ℝ) + 1)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hterm_nonneg : 0 ≤ term13 a n := by
    unfold term13
    exact pow_nonneg hbase_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
  unfold term13
  exact hpow.trans (le_of_eq hexp)

theorem p1_3 : p1_3_stmt := by
  intro a
  unfold convergesAt13
  constructor
  · intro hconv
    by_contra hle
    push Not at hle
    have hzero := tendsto_terms_zero_of_summable_conditional hconv
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ term13 a n := by
      intro n
      unfold term13
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hdiv : a / ((n : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hpos.le
      have hbase : 1 ≤ 1 - a / ((n : ℝ) + 1) := by linarith
      calc (1 : ℝ) = 1 ^ ((n + 1) ^ 2) := by simp
        _ ≤ (1 - a / ((n : ℝ) + 1)) ^ ((n + 1) ^ 2) :=
            pow_le_pow_left₀ zero_le_one hbase _
    have hcontra := ge_of_tendsto' hzero hge
    norm_num at hcontra
  · intro ha
    have hsum := summable_unconditional_of_pos ha
    exact hsum.mono_filter (by
      show (SummationFilter.conditional ℕ).filter ≤ (SummationFilter.unconditional ℕ).filter
      exact SummationFilter.le_atTop)

end

end awesome_exams.ma127.final.y2023_spring.p1_3
