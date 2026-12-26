module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_3.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_3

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

private lemma rpow_le_two_of_one_le (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := by
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m ≤ 2 ^ m := Nat.le_of_lt m.lt_two_pow_self
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
      ((2 : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hpos) hm_le (by positivity)
  have h2 : ((2 : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hmul : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by
      field_simp [hmne]
    rw [hmul, Real.rpow_one]
  exact h1.trans (le_of_eq h2)

private lemma rpow_le_two (n : ℕ) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ 2 := by
  have h := rpow_le_two_of_one_le (n + 1) (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma term13_ge (n : ℕ) :
    (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ term13 n := by
  unfold term13
  have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow := rpow_le_two n
  have hden_le : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1) * 2 :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt hm_pos)
  have hden_pos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
    mul_pos hm_pos (Real.rpow_pos_of_pos hm_pos _)
  calc
    (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (((n : ℝ) + 1) * 2) := by
      field_simp
    _ ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1))) :=
      one_div_le_one_div_of_le hden_pos hden_le

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt series13
  intro hs
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hs
  have hH : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1))) atTop atTop := by
    have h0 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have h := h0.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [Finset.mul_sum] using h
  have hle : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range n, term13 i := by
    intro n
    apply Finset.sum_le_sum
    intro i _
    exact term13_ge i
  have hS_atTop : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term13 i) atTop atTop :=
    tendsto_atTop_mono hle hH
  exact (not_tendsto_nhds_of_tendsto_atTop hS_atTop l) hl

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_3
