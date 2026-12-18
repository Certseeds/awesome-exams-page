module

public import awesome_exams.ma101a.midterm.y2024_fall.p4.statement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p4

open Filter
open scoped Topology BigOperators

public section

private lemma hx_pos (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ∈ Finset.Icc (1 : ℕ) n) :
    0 < (i : ℝ) / (n : ℝ) ^ 2 := by
  have hii : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hni : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by positivity)

private lemma hx_le_inv_n (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ∈ Finset.Icc (1 : ℕ) n) :
    (i : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hii : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  calc
    (i : ℝ) / (n : ℝ) ^ 2 ≤ (n : ℝ) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hii (by positivity)
    _ = 1 / (n : ℝ) := by
      field_simp

private lemma hx_le_one (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ∈ Finset.Icc (1 : ℕ) n) :
    (i : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hn
  exact (hx_le_inv_n n hn i hi).trans h1

private lemma hx_lt_half_pi (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ∈ Finset.Icc (1 : ℕ) n) :
    (i : ℝ) / (n : ℝ) ^ 2 < Real.pi / 2 := by
  have h1 := hx_le_one n hn i hi
  have h2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  linarith

theorem p4_1 : p4_1_stmt := by
  intro n hn
  have hs : (Finset.Icc (1 : ℕ) n).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  refine ⟨?_, ?_⟩
  · exact Finset.sum_lt_sum_of_nonempty hs fun i hi => Real.sin_lt (hx_pos n hn i hi)
  · exact Finset.sum_lt_sum_of_nonempty hs fun i hi =>
      Real.lt_tan (hx_pos n hn i hi) (hx_lt_half_pi n hn i hi)

private lemma sum_Icc_cast_eq (n : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℕ) n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1)]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ n + 1), ih]
    push_cast
    ring

private lemma b_eq (n : ℕ) (hn : 1 ≤ n) :
    b n = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold b
  rw [← Finset.sum_div, sum_Icc_cast_eq]
  field_simp

private lemma tendsto_b : Tendsto b atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / 2 + (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 + (1 : ℝ) / 2 / (n : ℝ)) atTop
        (𝓝 ((1 : ℝ) / 2 + 0)) := by
      exact tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((1 : ℝ) / 2))
    rw [add_zero] at h1
    refine Filter.Tendsto.congr (fun n : ℕ => ?_) h1
    rw [div_div]
  have hb : (fun n : ℕ => (1 : ℝ) / 2 + (1 : ℝ) / (2 * (n : ℝ))) =ᶠ[atTop] b := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [b_eq n hn]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  exact Filter.Tendsto.congr' hb h

private lemma sum_cube_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) ^ 3 ≤ b n / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hstep : ∀ i ∈ Finset.Icc (1 : ℕ) n,
      ((i : ℝ) / (n : ℝ) ^ 2) ^ 3 ≤ ((i : ℝ) / (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    intro i hi
    have hx0 := hx_pos n hn i hi
    have hxi := hx_le_inv_n n hn i hi
    have hx2 : ((i : ℝ) / (n : ℝ) ^ 2) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hx0.le hxi 2
    calc
      ((i : ℝ) / (n : ℝ) ^ 2) ^ 3
          = ((i : ℝ) / (n : ℝ) ^ 2) * ((i : ℝ) / (n : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((i : ℝ) / (n : ℝ) ^ 2) * (1 / (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hx2 hx0.le
        _ = ((i : ℝ) / (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
            field_simp
  calc
    ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) ^ 3
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum hstep
    _ = (∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2)) / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_div]
    _ = b n / (n : ℝ) ^ 2 := rfl

private lemma sub_sin_sum_le (n : ℕ) (hn : 1 ≤ n) :
    b n - a n ≤ b n / (6 * (n : ℝ) ^ 2) := by
  have hsub : b n - a n =
      ∑ i ∈ Finset.Icc (1 : ℕ) n,
        ((i : ℝ) / (n : ℝ) ^ 2 - Real.sin ((i : ℝ) / (n : ℝ) ^ 2)) := by
    rw [b, a, Finset.sum_sub_distrib]
  rw [hsub]
  calc
    ∑ i ∈ Finset.Icc (1 : ℕ) n,
        ((i : ℝ) / (n : ℝ) ^ 2 - Real.sin ((i : ℝ) / (n : ℝ) ^ 2))
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) ^ 3 / 6 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hx0 := hx_pos n hn i hi
          have h := Real.sin_ge_sub_cube hx0.le
          linarith
    _ = (∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) ^ 3) / 6 := by
          rw [← Finset.sum_div]
    _ ≤ (b n / (n : ℝ) ^ 2) / 6 := by
          exact div_le_div_of_nonneg_right (sum_cube_le n hn) (by norm_num)
    _ = b n / (6 * (n : ℝ) ^ 2) := by
          rw [div_div, mul_comm]

private lemma tan_sub_le_cube {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.tan x - x ≤ x ^ 3 := by
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith
  have hxπ : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos x := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, hxπ⟩
    linarith [Real.pi_pos]
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hden_pos : 0 < 1 - x ^ 2 / 2 := by nlinarith
  have hsin : Real.sin x < x := Real.sin_lt hx0
  have hprod : 1 ≤ (1 + x ^ 2) * (1 - x ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2)]
  have hdiv1 : Real.sin x / Real.cos x ≤ x / Real.cos x :=
    div_le_div_of_nonneg_right hsin.le hcos_pos.le
  have hdiv2 : x / Real.cos x ≤ x / (1 - x ^ 2 / 2) :=
    div_le_div_of_nonneg_left hx0.le hden_pos hcos_ge
  have hdiv3 : x / (1 - x ^ 2 / 2) ≤ x * (1 + x ^ 2) := by
    rw [div_le_iff₀ hden_pos]
    calc x ≤ x * ((1 + x ^ 2) * (1 - x ^ 2 / 2)) := le_mul_of_one_le_right hx0.le hprod
      _ = x * (1 + x ^ 2) * (1 - x ^ 2 / 2) := by ring
  calc
    Real.tan x - x = Real.sin x / Real.cos x - x := by rw [Real.tan_eq_sin_div_cos]
    _ ≤ x / Real.cos x - x := by linarith
    _ ≤ x / (1 - x ^ 2 / 2) - x := by linarith
    _ ≤ x * (1 + x ^ 2) - x := by linarith
    _ = x ^ 3 := by ring

private lemma sub_tan_sum_le (n : ℕ) (hn : 1 ≤ n) :
    c n - b n ≤ b n / (n : ℝ) ^ 2 := by
  have hsub : c n - b n =
      ∑ i ∈ Finset.Icc (1 : ℕ) n,
        (Real.tan ((i : ℝ) / (n : ℝ) ^ 2) - (i : ℝ) / (n : ℝ) ^ 2) := by
    rw [c, b, Finset.sum_sub_distrib]
  rw [hsub]
  calc
    ∑ i ∈ Finset.Icc (1 : ℕ) n,
        (Real.tan ((i : ℝ) / (n : ℝ) ^ 2) - (i : ℝ) / (n : ℝ) ^ 2)
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) / (n : ℝ) ^ 2) ^ 3 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact tan_sub_le_cube (hx_pos n hn i hi) (hx_le_one n hn i hi)
    _ ≤ b n / (n : ℝ) ^ 2 := sum_cube_le n hn

private lemma tendsto_b_div_sq : Tendsto (fun n : ℕ => b n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact hpow.comp tendsto_natCast_atTop_atTop
  exact Filter.Tendsto.div_atTop tendsto_b hnat

private lemma tendsto_a : Tendsto a atTop (𝓝 (1 / 2)) := by
  have hδ : Tendsto (fun n : ℕ => b n / (6 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_b_div_sq.div_const (6 : ℝ)
    have h0 : (0 : ℝ) / 6 = 0 := by norm_num
    rw [h0] at h
    refine Filter.Tendsto.congr (fun n : ℕ => ?_) h
    rw [div_div, mul_comm]
  have hlow : Tendsto (fun n : ℕ => b n - b n / (6 * (n : ℝ) ^ 2)) atTop (𝓝 (1 / 2)) := by
    have := tendsto_b.sub hδ
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_b ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := (p4_1 n hn).1
    have h2 := sub_sin_sum_le n hn
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (p4_1 n hn).1.le

private lemma tendsto_c : Tendsto c atTop (𝓝 (1 / 2)) := by
  have hup : Tendsto (fun n : ℕ => b n + b n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have := tendsto_b.add tendsto_b_div_sq
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_b hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (p4_1 n hn).2.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := sub_tan_sum_le n hn
    linarith

theorem p4_2 : p4_2_stmt := by
  have h := tendsto_a.div tendsto_c (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have h1 : ((1 : ℝ) / 2) / (1 / 2) = 1 := by norm_num
  rw [h1] at h
  exact h

theorem p4_3 : p4_3_stmt := tendsto_a

theorem p4 : p4_stmt := ⟨p4_1, p4_2, p4_3⟩

end

end awesome_exams.ma101a.midterm.y2024_fall.p4
