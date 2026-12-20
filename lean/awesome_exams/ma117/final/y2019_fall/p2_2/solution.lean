module

public import awesome_exams.ma117.final.y2019_fall.p2_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Order.Lattice

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p2_2

public section

theorem p2_2 : p2_2_stmt := by
  intro c hc
  let P : ℝ → ℝ := fun x => x ^ 3 - 6 * x ^ 2 + 9 * x + c
  have hcont : Continuous P := by fun_prop
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < P x := by
    intro x hx
    have : P x = x * (x - 3) ^ 2 + c := by
      simp only [P]
      ring
    rw [this]
    have hnonneg : 0 ≤ x * (x - 3) ^ 2 := mul_nonneg hx (sq_nonneg _)
    linarith
  have hneg_left : P (-(c + 1)) < 0 := by
    have h : P (-(c + 1)) = -(c + 1) * (c + 4) ^ 2 + c := by
      simp only [P]
      ring
    rw [h]
    have hc1 : 0 < c + 1 := by linarith
    have hsq : 16 ≤ (c + 4) ^ 2 := by nlinarith [sq_nonneg (c + 4), sq_nonneg c]
    nlinarith
  have hexists : ∃ x : ℝ, P x = 0 := by
    have hle : -(c + 1) ≤ 0 := by linarith
    have hP0 : P 0 = c := by simp [P]
    have hmem : (0 : ℝ) ∈ Set.Icc (P (-(c + 1))) (P 0) := by
      constructor
      · exact le_of_lt hneg_left
      · rw [hP0]; exact hc.le
    have hivt := intermediate_value_Icc hle hcont.continuousOn hmem
    rcases hivt with ⟨x, hxI, hxP⟩
    exact ⟨x, hxP⟩
  have huniq_neg : ∀ x y : ℝ, x < 0 → y < 0 → P x = 0 → P y = 0 → x = y := by
    intro x y hx hy hPx hPy
    have hdiff : P y - P x = (y - x) * (x ^ 2 + x * y + y ^ 2 - 6 * (x + y) + 9) := by
      simp only [P]
      ring
    have hfac : 0 < x ^ 2 + x * y + y ^ 2 - 6 * (x + y) + 9 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (hx.ne)
      have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero (hy.ne)
      have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
      nlinarith
    have : P y - P x = 0 := by rw [hPx, hPy, sub_self]
    rw [hdiff] at this
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · linarith
  rcases hexists with ⟨x₀, hx₀⟩
  refine ⟨x₀, hx₀, ?_⟩
  intro y hy
  have hx0 : x₀ ≠ 0 := by
    intro h
    rw [h] at hx₀
    have := hpos 0 le_rfl
    linarith
  have hy0 : y ≠ 0 := by
    intro h
    have h0 := hy
    rw [h] at h0
    have := hpos 0 le_rfl
    linarith
  have hxs : x₀ < 0 := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact hlt
    · exfalso
      have := hpos _ hgt.le
      linarith
  have hys : y < 0 := by
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · exact hlt
    · exfalso
      have := hpos _ hgt.le
      linarith
  exact huniq_neg y x₀ hys hxs hy hx₀

end

end awesome_exams.ma117.final.y2019_fall.p2_2
