module

public import awesome_exams.ma101a.midterm.y2023_fall.p4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p4

open Filter
open scoped Topology BigOperators

public section

/-!
# MA101a 2023 秋 期中 第 4 题：解答

设 $a_n=\sum_{k=1}^n \frac1k\sin\frac1k$。用单调有界定理证明数列 $\{a_n\}$ 收敛：

- 通项非负：对 $k\ge 1$，$0<\frac1k\le 1<\pi$，故 $\sin\frac1k\ge 0$，
  从而 $\frac1k\sin\frac1k\ge 0$；
- 单调递增：$a_{n+1}=a_n+\frac1{n+1}\sin\frac1{n+1}\ge a_n$；
- 有界：由 $\sin\frac1k\le\frac1k$ 得 $\frac1k\sin\frac1k\le\frac1{k^2}$；
  再对 $n\ge 1$ 归纳证明 $\sum_{k=1}^n\frac1{k^2}\le 2-\frac1n\le 2$，故 $a_n\le 2$。

于是 `a` 单调且有上界，由 `tendsto_atTop_ciSup` 得 $a_n\to\sup_n a_n$。
-/

/-- 部分和 $a_n=\sum_{k=1}^n \frac1k\sin\frac1k$。 -/
private noncomputable def a (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) * Real.sin (1 / (k : ℝ))

/-- 通项 $\frac1k\sin\frac1k$ 对 $k\ge 1$ 非负。 -/
private lemma term_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (1 / (k : ℝ)) * Real.sin (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hle_one : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkpos]
    exact_mod_cast hk
  have hle_pi : 1 / (k : ℝ) ≤ Real.pi := hle_one.trans (by linarith [Real.pi_gt_three])
  exact mul_nonneg (le_of_lt hpos)
    (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hpos) hle_pi)

/-- 递推关系 $a_{n+1}=a_n+\frac1{n+1}\sin\frac1{n+1}$。 -/
private lemma a_succ (n : ℕ) :
    a (n + 1) = a n + (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (1 / ((n + 1 : ℕ) : ℝ)) := by
  unfold a
  rw [Finset.sum_Icc_succ_top (show (1 : ℕ) ≤ n + 1 by omega)]

/-- 部分和数列单调递增。 -/
private lemma a_mono : Monotone a := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [a_succ n]
  exact le_add_of_nonneg_right (term_nonneg (n + 1) (by omega))

/-- 平方倒数和的上界：对 $n\ge 1$，$\sum_{k=1}^n\frac1{k^2}\le 2-\frac1n$。 -/
private lemma sum_inv_sq_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (show (1 : ℕ) ≤ n + 1 by omega)]
    have hstep : (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      push_cast
      field_simp
      nlinarith
    calc
      ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) ^ 2 + (1 / ((n + 1 : ℕ) : ℝ)) ^ 2
          ≤ (2 - 1 / (n : ℝ)) + (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
            add_le_add ih hstep
      _ = 2 - 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- 部分和 $a_n$ 不超过平方倒数和。 -/
private lemma a_le_sum_inv_sq (n : ℕ) :
    a n ≤ ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) ^ 2 := by
  unfold a
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  calc
    (1 / (k : ℝ)) * Real.sin (1 / (k : ℝ))
        ≤ (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Real.sin_le (le_of_lt hpos)) (le_of_lt hpos)
    _ = (1 / (k : ℝ)) ^ 2 := by ring

/-- 部分和 $a_n$ 有上界 $2$。 -/
private lemma a_le_two (n : ℕ) : a n ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  · have h1 := a_le_sum_inv_sq n
    have h2 := sum_inv_sq_le n hn
    have h3 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- 部分和数列有上界。 -/
private lemma a_bddAbove : BddAbove (Set.range a) :=
  ⟨2, by rintro x ⟨n, rfl⟩; exact a_le_two n⟩

/-- 第 4 题：部分和数列 $a_n=\sum_{k=1}^n\frac1k\sin\frac1k$ 收敛（单调有界）。 -/
theorem p4 : p4_stmt := by
  refine ⟨⨆ n, a n, ?_⟩
  exact tendsto_atTop_ciSup a_mono a_bddAbove

end

end awesome_exams.ma101a.midterm.y2023_fall.p4
