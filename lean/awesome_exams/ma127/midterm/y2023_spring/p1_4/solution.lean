module

public import awesome_exams.ma127.midterm.y2023_spring.p1_4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_4

open Filter

@[expose] public section

private noncomputable def f14 (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2)

private lemma f14_nonneg (n : ℕ) : 0 ≤ f14 n := by
  unfold f14
  positivity

private lemma f14_antitone (n : ℕ) (hn : 1 ≤ n) : f14 (n + 1) ≤ f14 n := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnp1pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log hnpos
    exact_mod_cast Nat.le_succ n
  have hfp : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hfp' : 1 ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by linarith
  have hbase_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hsq_le : (1 + Real.log (n : ℝ)) ^ 2 ≤
      (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hden_le : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 :=
    mul_le_mul hbase_le hsq_le (sq_nonneg _) (le_of_lt hnp1pos)
  have hdenpos : 0 < (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 :=
    mul_pos hnpos (pow_pos (by linarith) 2)
  unfold f14
  exact one_div_le_one_div_of_le hdenpos hden_le

private lemma f14_summable : Summable f14 := by
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * f14 (2 ^ k)) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hbound : ∀ k : ℕ, (2 : ℝ) ^ k * f14 (2 ^ k) ≤ 4 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      intro k
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
        rw [Nat.cast_pow]
        norm_num
      have hpowpos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hfval : f14 (2 ^ k) =
          1 / ((2 : ℝ) ^ k * (1 + (k : ℝ) * Real.log 2) ^ 2) := by
        unfold f14
        rw [hcast, Real.log_pow]
      have hL : (2 : ℝ) ^ k * f14 (2 ^ k) = 1 / (1 + (k : ℝ) * Real.log 2) ^ 2 := by
        rw [hfval]
        field_simp [hpowpos.ne']
      rw [hL]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hlin : ((k : ℝ) + 1) / 2 ≤ 1 + (k : ℝ) * Real.log 2 := by
        nlinarith [Real.log_two_gt_d9]
      have hlinpos : 0 < ((k : ℝ) + 1) / 2 := by positivity
      have hsq : (((k : ℝ) + 1) / 2) ^ 2 ≤ (1 + (k : ℝ) * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ hlinpos.le hlin 2
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1]
      calc
        1 / (1 + (k : ℝ) * Real.log 2) ^ 2
            ≤ 1 / (((k : ℝ) + 1) / 2) ^ 2 :=
              one_div_le_one_div_of_le (pow_pos hlinpos 2) hsq
        _ = 4 / ((k : ℝ) + 1) ^ 2 := by
          have hk1pos : 0 < (k : ℝ) + 1 := by positivity
          field_simp [hk1pos.ne', hlinpos.ne']
          ring
    have hbound_sum : Summable (fun k : ℕ => 4 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hps : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
      have hshift : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr hps
      simpa [one_div, div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left 4
    refine Summable.of_nonneg_of_le ?_ ?_ hbound_sum
    · intro k
      exact mul_nonneg (by positivity) (f14_nonneg (2 ^ k))
    · intro k
      exact hbound k
  have hmono : ∀ᶠ k in atTop, f14 (k + 1) ≤ f14 k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact f14_antitone n hn
  exact (summable_condensed_iff_of_eventually_nonneg (Filter.Eventually.of_forall f14_nonneg)
    hmono).mp hcond

theorem p1_4 : p1_4_stmt := by
  intro a ha
  have hb : Summable (fun n : ℕ =>
      1 / (((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) :=
    (summable_nat_add_iff 1).mpr f14_summable
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ hb
  intro n
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hlogm : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg hm
  have hDpos : 0 < (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := pow_pos (by linarith) 2
  have ha_n := ha n
  have hterm : |(-1 : ℝ) ^ (n + 1) * a (n + 1) /
      (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2| =
      a (n + 1) / (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg ha_n.1, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hDpos]
  rw [hterm]
  calc
    a (n + 1) / (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2
        ≤ (1 / ((n + 1 : ℕ) : ℝ)) / (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right ha_n.2 (le_of_lt hDpos)
    _ = 1 / (((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := by
      have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm
      field_simp [hmpos.ne', hDpos.ne']

end

end awesome_exams.ma127.midterm.y2023_spring.p1_4
