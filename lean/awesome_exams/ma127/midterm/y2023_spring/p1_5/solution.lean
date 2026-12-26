module

public import awesome_exams.ma127.midterm.y2023_spring.p1_5.statement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_5

open Filter
open scoped Topology

@[expose] public section

private lemma conditional_summable_iff {f : ℕ → ℝ} :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hL
    simpa [Function.comp_def] using hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using hL

private lemma conditional_tendsto_zero {f : ℕ → ℝ}
    (h : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  rcases (conditional_summable_iff).mp h with ⟨L, hL⟩
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 L) := by
    have h' := hL.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h'
  have hsub : Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) - (∑ i ∈ Finset.range n, f i))
      atTop (𝓝 (L - L)) :=
    hshift.sub hL
  have hlim : L - L = (0 : ℝ) := by ring
  rw [hlim] at hsub
  refine hsub.congr (fun n => ?_)
  rw [Finset.sum_range_succ]
  ring

theorem p1_5 : p1_5_stmt := by
  intro a ha
  have hterm : Tendsto (fun n : ℕ => a (n + 1) * (-2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    conditional_tendsto_zero ha
  have hev : ∀ᶠ n in atTop, |a (n + 1)| ≤ 1 / (2 : ℝ) ^ (n + 1) := by
    have hnorm : Tendsto (fun n : ℕ => ‖a (n + 1) * (-2 : ℝ) ^ (n + 1)‖) atTop (𝓝 0) := by
      simpa using hterm.norm
    have h := hnorm.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h] with n hn
    have h2pos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have hn' : |a (n + 1) * (-2 : ℝ) ^ (n + 1)| ≤ 1 := by
      simpa [Real.norm_eq_abs] using hn
    have habs2 : |(-2 : ℝ) ^ (n + 1)| = (2 : ℝ) ^ (n + 1) := by
      rw [abs_pow, abs_neg]
      norm_num
    rw [abs_mul, habs2] at hn'
    rw [le_div_iff₀ h2pos]
    exact hn'
  have hgeom : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (n + 1)) := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) * ((1 : ℝ) / 2) ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k := 1) (r := ((1 : ℝ) / 2))
        (by norm_num)
      simpa using h
    have h := (summable_nat_add_iff 1).mpr hbase
    simpa using h
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  have hcast_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = ((1 : ℝ) / 2) ^ (n + 1) := by
    rw [one_div_pow]
  have hmul := mul_le_mul_of_nonneg_left hn hcast_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcast_nonneg]
  rw [hpow] at hmul
  exact hmul

end

end awesome_exams.ma127.midterm.y2023_spring.p1_5
