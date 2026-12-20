module

public import awesome_exams.ma117.final.y2015_fall.p2_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p2_1

open Filter
open scoped Topology

public section

private lemma sum_cos_sq (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2)
      = (n : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0)
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (by omega : 1 < n)
  have hshift :
      (∑ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2)
        = ∑ i ∈ Finset.range n,
            Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc (1 : ℕ) n, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    push_cast
    ring
  rw [hshift]
  let a : ℝ := 2 * Real.pi / (n : ℝ)
  let b : ℝ := 2 * Real.pi / (n : ℝ)
  have hterm : ∀ i ∈ Finset.range n,
      Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2
        = (1 : ℝ) / 2 + (1 : ℝ) / 2 * Real.cos (a * (i : ℝ) + b) := by
    intro i _
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.cos_sq]
    have harg : 2 * (((i : ℝ) + 1) * Real.pi / (n : ℝ)) = a * (i : ℝ) + b := by
      dsimp [a, b]
      field_simp [hn0]
    rw [harg]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsumcos : (∑ i ∈ Finset.range n, Real.cos (a * (i : ℝ) + b)) = 0 := by
    have h := Real.sin_mul_sum_cos n a b
    have harg : (n : ℝ) * a / 2 = Real.pi := by
      dsimp [a]
      field_simp [hn0]
    have hsin_ne : Real.sin (a / 2) ≠ 0 := by
      have ha : a / 2 = Real.pi / (n : ℝ) := by
        dsimp [a]
        field_simp [hn0]
      rw [ha]
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos Real.pi_pos hnpos
      · rw [div_lt_iff₀ hnpos]
        nlinarith [Real.pi_pos, hn1]
    have hzero :
        Real.sin (a / 2) * (∑ i ∈ Finset.range n, Real.cos (a * (i : ℝ) + b)) = 0 := by
      rw [h, harg, Real.sin_pi, zero_mul]
    exact (mul_eq_zero.mp hzero).resolve_left hsin_ne
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumcos]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero, add_zero]
  ring

theorem p2_1 : p2_1_stmt := by
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := Real.pi / 2))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [sum_cos_sq n hn]
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

end

end awesome_exams.ma117.final.y2015_fall.p2_1
