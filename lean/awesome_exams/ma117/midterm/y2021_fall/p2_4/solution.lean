module

public import awesome_exams.ma117.midterm.y2021_fall.p2_4.statement
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_4

open Filter Topology

public section

theorem p2_4 : p2_4_stmt := by
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (k : ℝ) ^ 5) =
        (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 *
          (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) / 12 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have heq : (fun n : ℕ => (∑ k ∈ Finset.range n, (k : ℝ) ^ 5) / (n : ℝ) ^ 6)
      =ᶠ[atTop] fun n : ℕ =>
        (1 / 12 : ℝ) * (1 - ((n : ℝ))⁻¹) ^ 2 *
          (2 - 2 * ((n : ℝ))⁻¹ - ((n : ℝ))⁻¹ ^ 2) := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hsum n]
    field_simp [hn0]
  have hu : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hc2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => 1 - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
    have := hc1.sub hu
    simpa using this
  have h1' : Tendsto (fun n : ℕ => (1 - ((n : ℝ))⁻¹) ^ 2) atTop (𝓝 1) := by
    have := h1.pow 2
    simpa using this
  have h2 : Tendsto (fun n : ℕ => 2 - 2 * ((n : ℝ))⁻¹ - ((n : ℝ))⁻¹ ^ 2) atTop (𝓝 2) := by
    have := (hc2.sub (hu.const_mul 2)).sub (hu.pow 2)
    simpa using this
  have hlim : Tendsto (fun n : ℕ =>
      (1 / 12 : ℝ) * (1 - ((n : ℝ))⁻¹) ^ 2 *
        (2 - 2 * ((n : ℝ))⁻¹ - ((n : ℝ))⁻¹ ^ 2)) atTop (𝓝 (1 / 6)) := by
    have := (h1'.mul h2).const_mul (1 / 12 : ℝ)
    convert this using 1
    · funext n
      ring
    · norm_num
  exact Filter.Tendsto.congr' heq.symm hlim

end

end awesome_exams.ma117.midterm.y2021_fall.p2_4
