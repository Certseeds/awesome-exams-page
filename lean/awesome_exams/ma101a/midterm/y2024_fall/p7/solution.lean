module

public import awesome_exams.ma101a.midterm.y2024_fall.p7.statement
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p7

open Filter
open scoped Topology BigOperators

public section

theorem p7 : p7_stmt := by
  -- 第一步：证明函数极限 `log (1 + x) / sin x → 1`（`x → 0`，`x ≠ 0`）。
  -- `log (1 + x) / x → 1`：由 `log` 在 1 处导数为 1 的割线极限得到。
  have hlog : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hderiv : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log (x := 1) one_ne_zero
    refine hderiv.tendsto_slope_zero.congr (fun x => ?_)
    simp [Real.log_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
  -- `sin x / x → 1`。
  have hsin : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  -- 相除得 `(log (1 + x) / x) / (sin x / x) → 1`。
  have hquot : Tendsto (fun x : ℝ => (Real.log (1 + x) / x) / (Real.sin x / x))
      (𝓝[≠] 0) (𝓝 1) := by
    have h := hlog.div hsin (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    exact h.congr fun x => rfl
  -- 化简为 `log (1 + x) / sin x → 1`（`x ≠ 0` 时商式恒等）。
  have hfun : Tendsto (fun x : ℝ => Real.log (1 + x) / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀ (by simpa using hx) (Real.log (1 + x)) (Real.sin x)
  -- 第二步：`1 / i → 0` 且最终非零（在 `𝓝[≠] 0` 中收敛）。
  have hφ : Tendsto (fun i : ℕ => 1 / (i : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    · filter_upwards [Filter.Ici_mem_atTop (1 : ℕ)] with i hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hi1 : 1 ≤ i := by simpa using hi
      have hi0 : (i : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : i ≠ 0)
      exact div_ne_zero one_ne_zero hi0
  -- 复合得逐项极限 `term i → 1`。
  have hterm : Tendsto (fun i : ℕ => term i) atTop (𝓝 1) :=
    (hfun.comp hφ).congr fun i => by simp [term]
  -- 第三步：对移位数列 `fun i => term (i + 1)` 用 Cesàro 平均。
  have hcesaro : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ Finset.range n, term (i + 1))
      atTop (𝓝 1) :=
    (hterm.comp (tendsto_add_atTop_nat 1)).cesaro
  -- 第四步：把 `range n` 上的平移和改写为 `Icc 1 n` 上的和，并转回 `avg`。
  refine hcesaro.congr (fun n => ?_)
  rw [avg]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) n, term i
      = ∑ i ∈ Finset.range n, term (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc (1 : ℕ) n]
    rw [Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [hsum]
  simp [one_div]

end

end awesome_exams.ma101a.midterm.y2024_fall.p7
