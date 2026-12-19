module

public import awesome_exams.ma101a.final.y2025_fall.p4.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p4

public section

/-- 第 4 题：取 $c=\ln 2$。对每个小区间 $[x_i,x_{i+1}]$ 用 Lagrange 中值定理，
$\ln x_{i+1}-\ln x_i = (x_{i+1}-x_i)/\xi_i$，其中 $\xi_i\in(x_i,x_{i+1})$；
由此逐项比较得到和非负且不超过 $\delta(x_{i+1}-x_i)$，求和即得结论。 -/
theorem p4 : p4_stmt := by
  refine ⟨Real.log 2, rfl, ?_⟩
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro n x hx0 hxn hmono hgap
  -- x 的每一项都 ≥ 1
  have hge : ∀ i : ℕ, i ≤ n → 1 ≤ x i := by
    intro i hi
    induction i with
    | zero => simp [hx0]
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hi
      have hk : k ≤ n := le_of_lt hkn
      have hxk := ih hk
      have hlt := hmono k hkn
      linarith
  -- 每个小区间上用中值定理得到对数的增量估计
  have hstep : ∀ i < n,
      0 ≤ Real.log (x (i + 1)) - Real.log (x i) -
            (x (i + 1) - x i) / x (i + 1) ∧
        Real.log (x (i + 1)) - Real.log (x i) -
            (x (i + 1) - x i) / x (i + 1) ≤ ε / 2 * (x (i + 1) - x i) := by
    intro i hi
    have hxi_ge : 1 ≤ x i := hge i (le_of_lt hi)
    have hxip1_ge : 1 ≤ x (i + 1) := hge (i + 1) (Nat.succ_le_of_lt hi)
    have hxi_pos : 0 < x i := by linarith
    have hxip1_pos : 0 < x (i + 1) := by linarith
    have hlt : x i < x (i + 1) := hmono i hi
    have hcont : ContinuousOn Real.log (Set.Icc (x i) (x (i + 1))) := by
      refine Real.continuousOn_log.mono ?_
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : x i ≤ z := hz.1
      linarith
    have hdiff : DifferentiableOn ℝ Real.log (Set.Ioo (x i) (x (i + 1))) := by
      intro z hz
      have hzpos : 0 < z := lt_trans hxi_pos hz.1
      exact (Real.differentiableAt_log hzpos.ne').differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope Real.log hlt hcont hdiff
    have hc_gt : x i < c := hc.1
    have hc_lt : c < x (i + 1) := hc.2
    have hc_pos : 0 < c := by linarith
    have hdelta_pos : 0 < x (i + 1) - x i := sub_pos.mpr hlt
    have hlog_eq : Real.log (x (i + 1)) - Real.log (x i) =
        (x (i + 1) - x i) / c := by
      have h1 : c⁻¹ = (Real.log (x (i + 1)) - Real.log (x i)) /
          (x (i + 1) - x i) := by
        rw [← Real.deriv_log c]
        exact hslope
      field_simp [hc_pos.ne', hdelta_pos.ne'] at h1 ⊢
      linarith
    have hterm_eq :
        Real.log (x (i + 1)) - Real.log (x i) -
            (x (i + 1) - x i) / x (i + 1) =
          (x (i + 1) - x i) * (x (i + 1) - c) / (c * x (i + 1)) := by
      rw [hlog_eq]
      field_simp [hc_pos.ne', hxip1_pos.ne']
    constructor
    · rw [hterm_eq]
      have hbc : 0 ≤ x (i + 1) - c := le_of_lt (sub_pos.mpr hc_lt)
      have hnum : 0 ≤ (x (i + 1) - x i) * (x (i + 1) - c) :=
        mul_nonneg hdelta_pos.le hbc
      have hden : 0 < c * x (i + 1) := mul_pos hc_pos hxip1_pos
      exact div_nonneg hnum hden.le
    · rw [hterm_eq]
      have hgap_i : x (i + 1) - x i < ε / 2 := hgap i hi
      have hdiff_lt : x (i + 1) - c < ε / 2 := by
        have : x (i + 1) - c < x (i + 1) - x i := by linarith
        linarith
      have hden_ge : 1 ≤ c * x (i + 1) := by
        have hc1 : 1 ≤ c := by linarith
        nlinarith [hxip1_ge]
      have hnum_le : (x (i + 1) - x i) * (x (i + 1) - c) ≤
          (x (i + 1) - x i) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hdiff_lt.le hdelta_pos.le
      calc
        (x (i + 1) - x i) * (x (i + 1) - c) / (c * x (i + 1))
            ≤ (x (i + 1) - x i) * (x (i + 1) - c) := by
              exact div_le_self (mul_nonneg hdelta_pos.le (by linarith)) hden_ge
        _ ≤ (x (i + 1) - x i) * (ε / 2) := hnum_le
        _ = ε / 2 * (x (i + 1) - x i) := by ring
  -- 定义误差项并求和
  let T : ℕ → ℝ := fun i =>
    Real.log (x (i + 1)) - Real.log (x i) - (x (i + 1) - x i) / x (i + 1)
  let S : ℝ := ∑ i ∈ Finset.range n, (x (i + 1) - x i) / x (i + 1)
  have hlog_tel : ∑ i ∈ Finset.range n, (Real.log (x (i + 1)) - Real.log (x i)) =
      Real.log 2 := by
    rw [Finset.sum_range_sub (fun i => Real.log (x i)) n, hxn, hx0, Real.log_one]
    simp
  have hT_sum : ∑ i ∈ Finset.range n, T i = Real.log 2 - S := by
    simp only [T, S, Finset.sum_sub_distrib, hlog_tel]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, T i :=
    Finset.sum_nonneg (fun i hi => (hstep i (Finset.mem_range.mp hi)).1)
  have hsum_le : ∑ i ∈ Finset.range n, T i ≤ ε / 2 := by
    calc
      ∑ i ∈ Finset.range n, T i
          ≤ ∑ i ∈ Finset.range n, (ε / 2) * (x (i + 1) - x i) := by
            apply Finset.sum_le_sum
            intro i hi
            exact (hstep i (Finset.mem_range.mp hi)).2
      _ = (ε / 2) * ∑ i ∈ Finset.range n, (x (i + 1) - x i) := by
            rw [Finset.mul_sum]
      _ = ε / 2 * (2 - 1) := by
            rw [Finset.sum_range_sub (fun i => x i) n, hxn, hx0]
      _ = ε / 2 := by ring
  -- 由 T 的和性质得到 |S - log 2| < ε
  have hlog2_le_S : Real.log 2 - S = ∑ i ∈ Finset.range n, T i := hT_sum.symm
  have hS_le : S ≤ Real.log 2 := by linarith
  have hdiff_bound : Real.log 2 - S ≤ ε / 2 := by
    rw [hlog2_le_S]
    exact hsum_le
  have habs : |S - Real.log 2| = Real.log 2 - S := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hS_le)]
  rw [habs]
  linarith

end

end awesome_exams.ma101a.final.y2025_fall.p4
