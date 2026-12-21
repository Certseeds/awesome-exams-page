module

public import awesome_exams.ma127.final.y2020_spring_2.p6.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p6

open Filter
open scoped Topology

public section

private lemma seqA6_odd (k : ℕ) : seqA6 (2 * k + 1) = 1 / ((k : ℝ) + 1) := by
  unfold seqA6
  have h0 : 2 * k + 1 ≠ 0 := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [ite_eq_right h0, ite_eq_left hmod]
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  push_cast
  ring

private lemma seqA6_even_succ (k : ℕ) :
    seqA6 (2 * (k + 1)) = -1 / ((k : ℝ) + 3) := by
  unfold seqA6
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have hmod : (2 * (k + 1)) % 2 ≠ 1 := by omega
  rw [ite_eq_right h0, ite_eq_right hmod]
  have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  push_cast
  ring

private lemma partial_sum_even (k : ℕ) :
    (∑ n ∈ Finset.range (2 * (k + 1)), seqA6 n) =
      (3 : ℝ) / 2 - 1 / ((k : ℝ) + 2) := by
  induction k with
  | zero =>
      norm_num [seqA6, Finset.sum_range_succ]
  | succ k ih =>
      have h : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [seqA6_even_succ k, seqA6_odd (k + 1), ih]
      push_cast
      field_simp
      ring

private lemma partial_sum_odd (k : ℕ) :
    (∑ n ∈ Finset.range (2 * k + 1), seqA6 n) =
      (3 : ℝ) / 2 - 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  induction k with
  | zero =>
      norm_num [seqA6, Finset.sum_range_succ]
  | succ k ih =>
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [seqA6_odd k, h2, seqA6_even_succ k, ih]
      push_cast
      field_simp
      ring

private lemma partial_sum_bound (N : ℕ) (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.range N, seqA6 n) - (3 : ℝ) / 2| ≤ 4 / ((N : ℝ) + 1) := by
  rcases Nat.even_or_odd' N with ⟨k, hk | hk⟩
  · have hk0 : k ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    subst hk
    subst hm
    push_cast
    rw [partial_sum_even m]
    have hsub : ((3 : ℝ) / 2 - 1 / ((m : ℝ) + 2)) - (3 : ℝ) / 2 =
        -(1 / ((m : ℝ) + 2)) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity : 0 < 1 / ((m : ℝ) + 2))]
    have hpos1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    nlinarith
  · subst hk
    push_cast
    rw [partial_sum_odd k]
    have hsub : ((3 : ℝ) / 2 - 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) - (3 : ℝ) / 2 =
        -(1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2)) := by ring
    rw [hsub, abs_neg]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2) := by positivity
    rw [abs_of_pos hpos]
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      linarith
    have hR : (4 : ℝ) / ((2 * (k : ℝ) + 1) + 1) =
        1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [hR]
    linarith

theorem p6 : p6_stmt := by
  unfold p6_stmt
  have hbound : ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Finset.range N, seqA6 n) - (3 : ℝ) / 2| ≤ 4 / ((N : ℝ) + 1) := by
    rw [eventually_atTop]
    exact ⟨1, fun N hN => partial_sum_bound N hN⟩
  have hupper : Tendsto (fun N : ℕ => (4 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 : ℝ)
    simpa [div_eq_mul_inv, mul_one] using h
  have habs : Tendsto (fun N : ℕ => |(∑ n ∈ Finset.range N, seqA6 n) - (3 : ℝ) / 2|)
      atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun N => abs_nonneg _
    · exact hbound
    · exact hupper
  have hdiff : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, seqA6 n) - (3 : ℝ) / 2)
      atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have hconst : Tendsto (fun _ : ℕ => (3 : ℝ) / 2) atTop (nhds ((3 : ℝ) / 2)) :=
    tendsto_const_nhds
  have hsum := hconst.add hdiff
  simpa [add_sub_cancel_left, add_zero] using hsum

end

end awesome_exams.ma127.final.y2020_spring_2.p6
