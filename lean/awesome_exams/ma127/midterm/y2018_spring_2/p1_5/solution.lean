module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_5.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_5

open Filter
open scoped Topology

@[expose] public section

private lemma summable_conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private noncomputable def u15 (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) - ((n : ℝ) + 1)

private lemma u15_eq_inv (n : ℕ) :
    u15 n = 1 / (Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1)) := by
  unfold u15
  have hsq : Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hden_pos : 0 < Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  rw [eq_div_iff hden_pos.ne']
  nlinarith [hsq]

private lemma u15_pos (n : ℕ) : 0 < u15 n := by
  rw [u15_eq_inv]
  exact div_pos zero_lt_one
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity))

private lemma u15_antitone : Antitone u15 := by
  intro a b hab
  rw [u15_eq_inv, u15_eq_inv]
  have hac : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hab 1
  have hpow : ((a : ℝ) + 1) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hac 2
  have hsq : ((a : ℝ) + 1) ^ 2 + 1 ≤ ((b : ℝ) + 1) ^ 2 + 1 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hden_le : Real.sqrt (((a : ℝ) + 1) ^ 2 + 1) + ((a : ℝ) + 1) ≤
      Real.sqrt (((b : ℝ) + 1) ^ 2 + 1) + ((b : ℝ) + 1) := by linarith
  have hden_pos : 0 < Real.sqrt (((a : ℝ) + 1) ^ 2 + 1) + ((a : ℝ) + 1) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  exact one_div_le_one_div_of_le hden_pos hden_le

private lemma u15_tendsto_zero : Tendsto u15 atTop (𝓝 (0 : ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hden_atTop : Tendsto
      (fun n : ℕ => Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1))
      atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) (fun n => ?_) hnat
    linarith [Real.sqrt_nonneg (((n : ℝ) + 1) ^ 2 + 1)]
  have hinv := hden_atTop.inv_tendsto_atTop
  refine hinv.congr' (Eventually.of_forall fun n => ?_)
  simp [u15_eq_inv, one_div]

private lemma sqrt_sq_add_one_le (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) ≤ 2 * ((n : ℝ) + 1) := by
  have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hm2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm1 2
  have hsq : ((n : ℝ) + 1) ^ 2 + 1 ≤ (2 * ((n : ℝ) + 1)) ^ 2 := by
    nlinarith [hm2]
  calc
    Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) ≤
        Real.sqrt ((2 * ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ((n : ℝ) + 1) := Real.sqrt_sq (by positivity)

private lemma u15_ge (n : ℕ) :
    (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ u15 n := by
  rw [u15_eq_inv]
  have hm_pos : 0 < (n : ℝ) + 1 := by positivity
  have hsqrt_le := sqrt_sq_add_one_le n
  have hden_le : Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1) ≤
      3 * ((n : ℝ) + 1) := by linarith
  have hden_pos : 0 < Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hm_pos
  calc
    (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (3 * ((n : ℝ) + 1)) := by
      field_simp
    _ ≤ 1 / (Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1)) :=
      one_div_le_one_div_of_le hden_pos hden_le

private lemma abs_term15_eq (n : ℕ) : |term15 n| = u15 n := by
  have hpos : 0 < Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) - ((n : ℝ) + 1) := u15_pos n
  unfold term15 u15
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  have hseries : series15 := by
    unfold series15
    obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
      u15_antitone u15_tendsto_zero
    have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term15 i) atTop (𝓝 (-l)) := by
      have h := hl.neg
      have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, term15 i) =
          fun n : ℕ => -(∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u15 i) := by
        funext n
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold term15 u15
        rw [pow_succ]
        ring
      rw [hfun]
      exact h
    exact summable_conditional_of_tendsto hsum
  have hnotabs : ¬ absSeries15 := by
    intro habs
    obtain ⟨a, ha⟩ := habs
    have hH : Tendsto (fun n : ℕ =>
        ∑ i ∈ Finset.range n, (1 / 3 : ℝ) * (1 / ((i : ℝ) + 1))) atTop atTop := by
      have h0 := Real.tendsto_sum_range_one_div_nat_succ_atTop
      have h := h0.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
      simpa [Finset.mul_sum] using h
    have hle : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, (1 / 3 : ℝ) * (1 / ((i : ℝ) + 1)) ≤
          ∑ i ∈ Finset.range n, |term15 i| := by
      intro n
      apply Finset.sum_le_sum
      intro i _
      rw [abs_term15_eq]
      exact u15_ge i
    have hS_atTop : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, |term15 i|)
        atTop atTop := tendsto_atTop_mono hle hH
    exact (not_tendsto_nhds_of_tendsto_atTop hS_atTop a) ha.tendsto_sum_nat
  exact ⟨hseries, hnotabs⟩

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_5
