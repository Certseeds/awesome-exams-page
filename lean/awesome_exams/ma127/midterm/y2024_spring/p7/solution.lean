module

public import awesome_exams.ma127.midterm.y2024_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p7

open Filter
open scoped Topology

@[expose] public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

theorem p7_1 : p7_1_stmt := by
  unfold p7_1_stmt absSeries71
  have hser : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hser
  unfold term71
  rw [abs_mul, abs_pow]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow, one_mul]
  have harg : (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) = 1 / (((n : ℝ) + 1) ^ 2) := by
    push_cast
    ring
  rw [harg]
  have hx : 0 ≤ 1 / (((n : ℝ) + 1) ^ 2) := by positivity
  calc
    |Real.sin (1 / (((n : ℝ) + 1) ^ 2))| ≤ |1 / (((n : ℝ) + 1) ^ 2)| :=
      Real.abs_sin_le_abs
    _ = 1 / (((n : ℝ) + 1) ^ 2) := abs_of_nonneg hx

private noncomputable def b72 (n : ℕ) : ℝ :=
  1 / (2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2)

private lemma b72_den_pos (n : ℕ) :
    0 < 2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  have h1 : 0 ≤ (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

private lemma b72_pos (n : ℕ) : 0 < b72 n := by
  unfold b72
  exact one_div_pos.mpr (b72_den_pos n)

private lemma b72_antitone : Antitone b72 := by
  apply antitone_nat_of_succ_le
  intro n
  unfold b72
  have hpos1 := b72_den_pos n
  have hpos2 := b72_den_pos (n + 1)
  have hle : 2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
      2 * (((n + 1) + 1 : ℕ) : ℝ) + (Real.sin (((n + 1) + 1 : ℕ) : ℝ)) ^ 2 := by
    have hs_le : (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hs_nonneg : 0 ≤ (Real.sin (((n + 1) + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    push_cast at hs_le hs_nonneg ⊢
    nlinarith
  exact one_div_le_one_div_of_le hpos1 hle

private lemma b72_tendsto_zero : Tendsto b72 atTop (𝓝 (0 : ℝ)) := by
  have h0 : ∀ n : ℕ, 0 ≤ b72 n := fun n => (b72_pos n).le
  have hle : ∀ n : ℕ, b72 n ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    intro n
    unfold b72
    have hdenpos := b72_den_pos n
    have hden_ge : 2 * ((n : ℝ) + 1) ≤
        2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      have hs_nonneg : 0 ≤ (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
      push_cast at hs_nonneg ⊢
      nlinarith
    have hpos_bound : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have := one_div_le_one_div_of_le hpos_bound hden_ge
    simpa using this
  have hlim : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := hbase.const_mul (1 / 2)
    have hfun : (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) =
        fun n : ℕ => 1 / (2 * ((n : ℝ) + 1)) := by
      funext n
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hfun] at h
    simpa using h
  exact squeeze_zero h0 hle hlim

private lemma term72_eq_sign (n : ℕ) :
    term72 n = (-1 : ℝ) ^ n * b72 n := by
  unfold term72 b72
  have hsign : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]
    norm_num
  rw [hsign]
  have hD := (b72_den_pos n).ne'
  field_simp [hD]

private lemma abs_term72_eq (n : ℕ) : |term72 n| = b72 n := by
  unfold term72 b72
  have hD := b72_den_pos n
  rw [abs_div, abs_pow, abs_of_pos hD]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow]

private lemma series72_converges : series72 := by
  unfold series72
  obtain ⟨l, hl⟩ := b72_antitone.tendsto_alternating_series_of_tendsto_zero
    b72_tendsto_zero
  have hfun : (fun N : ℕ => ∑ i ∈ Finset.range N, term72 i) =
      fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b72 i := by
    funext N
    apply Finset.sum_congr rfl
    intro i _
    exact term72_eq_sign i
  apply conditional_of_tendsto (l := l)
  rw [hfun]
  exact hl

private lemma absSeries72_not : ¬ absSeries72 := by
  intro hs
  unfold absSeries72 at hs
  have hb : Summable b72 := by
    refine hs.congr ?_
    intro n
    exact abs_term72_eq n
  have hg_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) := by
    intro n
    positivity
  have hg_le : ∀ n : ℕ, (1 : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) ≤ b72 n := by
    intro n
    unfold b72
    have hdenpos := b72_den_pos n
    have hdenle : 2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
        3 * ((n + 1 : ℕ) : ℝ) := by
      have hs_le : (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hc : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        push_cast
        linarith
      nlinarith
    exact one_div_le_one_div_of_le hdenpos hdenle
  have hg_summ : Summable (fun n : ℕ => (1 : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le hg_nonneg hg_le hb
  have hscaled := hg_summ.mul_left 3
  have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hscaled.congr ?_
    intro n
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hshift
  exact Real.not_summable_one_div_natCast hharm

theorem p7_2 : p7_2_stmt := by
  unfold p7_2_stmt
  exact ⟨series72_converges, absSeries72_not⟩

end

end awesome_exams.ma127.midterm.y2024_spring.p7
