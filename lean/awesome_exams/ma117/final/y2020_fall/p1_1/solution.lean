module

public import awesome_exams.ma117.final.y2020_fall.p1_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p1_1

public section

private lemma roots_le_neg_one {z : ℝ} (hz : poly1_1 z = 0) : z ≤ -1 := by
  by_contra h
  have hzgt : -1 < z := lt_of_not_ge h
  have hfac : poly1_1 z = (z - 1) ^ 2 * (z + 2) + 1 := by
    unfold poly1_1; ring
  have hsq : 0 ≤ (z - 1) ^ 2 := sq_nonneg _
  have hz2 : 0 < z + 2 := by linarith
  have : 0 < (z - 1) ^ 2 * (z + 2) + 1 := by positivity
  linarith

theorem p1_1 : p1_1_stmt := by
  -- Existence by the intermediate value theorem on `[-3, -2]`.
  have hcont : Continuous poly1_1 := by
    unfold poly1_1
    fun_prop
  have h13 : poly1_1 (-3) = -15 := by unfold poly1_1; norm_num
  have h12 : poly1_1 (-2) = 1 := by unfold poly1_1; norm_num
  have hsub : (0 : ℝ) ∈ Set.Icc (poly1_1 (-3)) (poly1_1 (-2)) := by
    rw [h13, h12]
    constructor <;> norm_num
  obtain ⟨x, hxmem, hx⟩ :=
    intermediate_value_Icc (show (-3 : ℝ) ≤ -2 by norm_num) hcont.continuousOn hsub
  have hx0 : poly1_1 x = 0 := hx
  refine ⟨x, hx0, ?_⟩
  -- Uniqueness: any root satisfies `y ≤ -1`; then algebraic factorization gives uniqueness.
  intro y hy0
  have hxle : x ≤ -1 := roots_le_neg_one hx0
  have hyle : y ≤ -1 := roots_le_neg_one hy0
  by_contra hne
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : poly1_1 y - poly1_1 x = (y - x) * (y ^ 2 + y * x + x ^ 2 - 3) := by
    unfold poly1_1; ring
  rw [hy0, hx0, sub_self] at hdiff
  have hquad : y ^ 2 + y * x + x ^ 2 - 3 = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · exact absurd h hyx
    · exact h
  have hsum : 3 < y ^ 2 + y * x + x ^ 2 := by
    -- Both `x, y ≤ -1`, and they are distinct.
    have h1 : 1 ≤ -x := by linarith
    have h2 : 1 ≤ -y := by linarith
    have hne' : -x ≠ -y := by intro h; apply hne; linarith
    have ha2 : 0 ≤ (-x) ^ 2 - 1 := by nlinarith
    have hb2 : 0 ≤ (-y) ^ 2 - 1 := by nlinarith
    have hab : 0 ≤ (-x) * (-y) - 1 := by nlinarith
    have hstrict : 0 < (-x) ^ 2 - 1 ∨ 0 < (-y) ^ 2 - 1 := by
      rcases lt_or_eq_of_le h1 with hxgt | hxeq
      · left; nlinarith
      · right
        have hygt : 1 < -y := lt_of_le_of_ne h2 (by intro h; apply hne'; linarith)
        nlinarith
    have hgoal : 3 < (-x) ^ 2 + (-y) * (-x) + (-y) ^ 2 := by
      rcases hstrict with h | h <;> nlinarith
    have heq : (-x) ^ 2 + (-y) * (-x) + (-y) ^ 2 = y ^ 2 + y * x + x ^ 2 := by ring
    linarith
  linarith

end

end awesome_exams.ma117.final.y2020_fall.p1_1
