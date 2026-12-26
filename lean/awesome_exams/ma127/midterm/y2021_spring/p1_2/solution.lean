module

public import awesome_exams.ma127.midterm.y2021_spring.p1_2.statement
import Mathlib.Analysis.PSeries

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_2

@[expose] public section

open Filter
open scoped Topology

theorem p1_2 : p1_2_stmt := by
  intro a ha l hl hlim
  -- l ≥ 0，从而 l > 0
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) * a n := fun n =>
    mul_nonneg (Nat.cast_nonneg n) (le_of_lt (ha n))
  have hl_nonneg : 0 ≤ l := ge_of_tendsto hlim (Eventually.of_forall hnonneg)
  have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg (Ne.symm hl)
  -- 最终有 (n : ℝ) * a n > l / 2
  have hev : ∀ᶠ n : ℕ in atTop, l / 2 < (n : ℝ) * a n :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hl_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  -- 假设 Summable a 推出矛盾
  intro hsum
  let c : ℝ := l / 2
  let N0 : ℕ := max N 1
  have hc_pos : 0 < c := by
    dsimp [c]
    exact half_pos hl_pos
  have hstep : ∀ n : ℕ, c / ((n + N0 : ℕ) : ℝ) ≤ a (n + N0) := by
    intro n
    have hgeN : N ≤ n + N0 := by
      have h1 : N ≤ N0 := le_max_left N 1
      have h2 : N0 ≤ n + N0 := Nat.le_add_left N0 n
      exact le_trans h1 h2
    have hlt : c < ((n + N0 : ℕ) : ℝ) * a (n + N0) := hN (n + N0) hgeN
    have hpos : 0 < ((n + N0 : ℕ) : ℝ) := by
      rw [Nat.cast_pos]
      have : 1 ≤ N0 := le_max_right N 1
      omega
    rw [div_le_iff₀ hpos]
    rw [mul_comm]
    exact le_of_lt hlt
  have hsum_shift : Summable (fun n : ℕ => a (n + N0)) :=
    (summable_nat_add_iff N0).mpr hsum
  have hsum_shift2 : Summable (fun n : ℕ => c / ((n + N0 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun n => div_nonneg hc_pos.le (Nat.cast_nonneg _))
      hstep hsum_shift
  have hsum_c : Summable (fun n : ℕ => c / (n : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => c / (n : ℝ)) N0).mp hsum_shift2
    exact h
  have hsum_one : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    have h := hsum_c.mul_left c⁻¹
    have hcne : c ≠ 0 := hc_pos.ne'
    have hfun : (fun n : ℕ => c⁻¹ * (c / (n : ℝ))) = fun n : ℕ => (1 : ℝ) / (n : ℝ) := by
      funext n
      field_simp [hcne]
    rw [← hfun]
    exact h
  exact Real.not_summable_one_div_natCast hsum_one

end

end awesome_exams.ma127.midterm.y2021_spring.p1_2
