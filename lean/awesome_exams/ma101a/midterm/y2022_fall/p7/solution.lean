module

public import awesome_exams.ma101a.midterm.y2022_fall.p7.statement
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Bound

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p7

open Filter
open scoped Topology

public section

/-- 第 7 题：由条件推出 `|f a - f b| < 1/a + 1/b`，从而 `f` 在 `[1,∞)` 上满足
Cauchy 准则；用实数完备性得序列极限，再验证函数极限。 -/
theorem p7 : p7_stmt := by
  intro f hf
  have hbound : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → |f a - f b| < 1 / a + 1 / b := by
    intro a b ha hb
    have h1 := hf a b ha hb
    have h2 := hf b a hb ha
    rw [abs_lt]
    constructor <;> linarith
  have hcauchy : CauchySeq (fun n : ℕ => f (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N 1, ?_⟩
    intro m hm n hn
    have hM1 : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right N 1)
    have hMpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hM1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right N 1) hm)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right N 1) hn)
    have hNlt : 2 / ε < ((max N 1 : ℕ) : ℝ) := by
      exact lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have h2M : 2 / ((max N 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hMpos]
      rw [div_lt_iff₀ hε] at hNlt
      nlinarith
    have h1m : 1 / (m : ℝ) ≤ 1 / ((max N 1 : ℕ) : ℝ) := by
      gcongr
    have h1n : 1 / (n : ℝ) ≤ 1 / ((max N 1 : ℕ) : ℝ) := by
      gcongr
    have hle : 1 / (m : ℝ) + 1 / (n : ℝ) ≤ 2 / ((max N 1 : ℕ) : ℝ) := by
      have h := add_le_add h1m h1n
      have h' : (1 : ℝ) / ((max N 1 : ℕ) : ℝ) + 1 / ((max N 1 : ℕ) : ℝ) =
          2 / ((max N 1 : ℕ) : ℝ) := by ring
      linarith
    have hb := hbound (m : ℝ) (n : ℝ) hm1 hn1
    have hlt : 1 / (m : ℝ) + 1 / (n : ℝ) < ε := lt_of_le_of_lt hle h2M
    rw [Real.dist_eq]
    exact lt_trans hb hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by linarith)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 / ε)
  let N : ℕ := max (max N0 1) N1
  refine ⟨(N : ℝ), ?_⟩
  intro x hx
  have hN0le : N0 ≤ N := le_trans (le_max_left N0 1) (le_max_left (max N0 1) N1)
  have hN1le : N1 ≤ N := le_max_right (max N0 1) N1
  have hNge1 : 1 ≤ N := le_trans (le_max_right N0 1) (le_max_left (max N0 1) N1)
  have hNge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  have hx1 : (1 : ℝ) ≤ x := le_trans hNge1R hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNlt : 4 / ε < (N : ℝ) := by
    exact lt_of_lt_of_le hN1 (Nat.cast_le.mpr hN1le)
  have h2N : 2 / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hNlt
    nlinarith
  have hfxN := hbound x (N : ℝ) hx1 hNge1R
  have h1x : 1 / x ≤ 1 / (N : ℝ) :=
    one_div_le_one_div_of_le hNpos hx
  have hxNle : 1 / x + 1 / (N : ℝ) ≤ 2 / (N : ℝ) := by
    have h : 1 / x + 1 / (N : ℝ) ≤ 1 / (N : ℝ) + 1 / (N : ℝ) :=
      add_le_add h1x (le_refl (1 / (N : ℝ)))
    have h' : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by
      field_simp [hNpos.ne']
      ring
    linarith
  have hfxNlt : |f x - f (N : ℝ)| < ε / 2 :=
    lt_trans hfxN (lt_of_le_of_lt hxNle h2N)
  have hNL : dist (f (N : ℝ)) L < ε / 2 := hN0 N hN0le
  have hd1 : dist (f x) (f (N : ℝ)) < ε / 2 := by
    rwa [Real.dist_eq]
  have htri := dist_triangle (f x) (f (N : ℝ)) L
  linarith

end

end awesome_exams.ma101a.midterm.y2022_fall.p7
