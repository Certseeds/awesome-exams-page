module

public import awesome_exams.ma203a.final.y2022_fall_b.p5.statement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p5

@[expose] public section

/-- 5-1：在 $[0, \pi/2]$ 上不一致收敛。 -/
theorem p5_1 : p5_1_stmt := by
  rintro ⟨S, hS⟩
  have hc := hS.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hc
  obtain ⟨N, hN⟩ := hc 1 (by norm_num : (0 : ℝ) < 1)
  let M : ℕ := max N 20
  have hM20 : 20 ≤ M := le_max_right N 20
  have hMN : N ≤ M := le_max_left N 20
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set x₀ : ℝ := Real.pi / (8 * M) with hx0_def
  have hx0_pos : 0 < x₀ := by rw [hx0_def]; positivity
  have hx0_mem : x₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    refine ⟨le_of_lt hx0_pos, ?_⟩
    rw [hx0_def]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [Real.pi_pos]
  have hdist := hN (2 * M) (by omega) M hMN x₀ hx0_mem
  have hsin_pi8 : (1 / 4 : ℝ) < Real.sin (Real.pi / 8) := by
    have h := Real.sin_gt_sub_cube (x := Real.pi / 8) (by positivity)
    nlinarith [Real.pi_gt_three, Real.pi_lt_four, sq_nonneg (Real.pi / 8)]
  have hsum_le : ∀ n ∈ Finset.Ico M (2 * M), (1 / 12 : ℝ) ≤ f n x₀ := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnR : (M : ℝ) ≤ n := by exact_mod_cast hn1
    have hnR2 : (n : ℝ) < 2 * M := by exact_mod_cast hn2
    have harg_lo : Real.pi / 8 ≤ (n : ℝ) * x₀ := by
      rw [hx0_def]
      have hcalc : (n : ℝ) * (Real.pi / (8 * M)) = ((n : ℝ) / M) * (Real.pi / 8) := by
        field_simp
      rw [hcalc]
      have hratio : 1 ≤ (n : ℝ) / M := (one_le_div hMpos).mpr hnR
      nlinarith [Real.pi_pos]
    have harg_hi : (n : ℝ) * x₀ ≤ Real.pi / 4 := by
      rw [hx0_def]
      have h1 : (n : ℝ) * (Real.pi / (8 * M)) ≤ (2 * M) * (Real.pi / (8 * M)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hnR2) (by positivity)
      have h2 : (2 * (M : ℝ)) * (Real.pi / (8 * M)) = Real.pi / 4 := by field_simp; ring
      linarith
    have hsin : (1 / 4 : ℝ) < Real.sin ((n : ℝ) * x₀) := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (x := Real.pi / 8) (y := (n : ℝ) * x₀) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) harg_lo
      linarith
    have hden_pos : 0 < Real.exp ((n : ℝ) * x₀) := Real.exp_pos _
    have hden_hi : Real.exp ((n : ℝ) * x₀) < 3 := by
      have h1 : (n : ℝ) * x₀ < 1 := by linarith [Real.pi_lt_four]
      have h2 := Real.exp_lt_exp.mpr h1
      have h3 := Real.exp_one_lt_three
      linarith
    rw [f]
    apply (le_div_iff₀ hden_pos).mpr
    nlinarith
  have hsumIco : (1 / 12 : ℝ) * M ≤ ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := by
    calc (1 / 12 : ℝ) * M = ∑ _n ∈ Finset.Ico M (2 * M), (1 / 12 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico]
          have h2M : 2 * M - M = M := by omega
          rw [h2M]
          ring
      _ ≤ ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := Finset.sum_le_sum hsum_le
  have hdiff_eq : partialSum (2 * M) x₀ - partialSum M x₀ =
      ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := by
    unfold partialSum
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ 2 * M)]
    ring
  rw [Real.dist_eq, abs_lt] at hdist
  have hMre : (20 : ℝ) ≤ M := by exact_mod_cast hM20
  rw [hdiff_eq] at hdist
  linarith [hdist.2]

/-- 5-2：在 $[\delta, \pi/2]$ 上一致收敛。 -/
theorem p5_2 : p5_2_stmt := by
  intro δ hδ
  obtain ⟨hδ0, _⟩ := hδ
  have hq0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have hq1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ0)
  have hu : Summable fun n : ℕ => Real.exp (-δ) ^ n :=
    summable_geometric_of_lt_one (le_of_lt hq0) hq1
  refine ⟨fun x => ∑' n : ℕ, f n x, ?_⟩
  have h := tendstoUniformlyOn_tsum_nat (f := f) (u := fun n : ℕ => Real.exp (-δ) ^ n)
    hu (s := Set.Icc δ (Real.pi / 2)) ?_
  · change TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, f n x)
      (fun x => ∑' n : ℕ, f n x) Filter.atTop (Set.Icc δ (Real.pi / 2))
    exact h
  · intro n x hx
    have hnx : (n : ℝ) * δ ≤ (n : ℝ) * x :=
      mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n)
    have hden : Real.exp ((n : ℝ) * δ) ≤ Real.exp ((n : ℝ) * x) :=
      Real.exp_le_exp.mpr hnx
    have heq : (Real.exp (-δ)) ^ n = 1 / Real.exp ((n : ℝ) * δ) := by
      rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div]
    rw [Real.norm_eq_abs, f, abs_div, abs_of_pos (Real.exp_pos _)]
    calc |Real.sin ((n : ℝ) * x)| / Real.exp ((n : ℝ) * x)
        ≤ 1 / Real.exp ((n : ℝ) * x) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          exact Real.abs_sin_le_one _
      _ ≤ 1 / Real.exp ((n : ℝ) * δ) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hden
      _ = Real.exp (-δ) ^ n := heq.symm

end

end awesome_exams.ma203a.final.y2022_fall_b.p5
