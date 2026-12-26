module

public import awesome_exams.ma102a.midterm.y2021_spring.p2.statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p2

@[expose] public section

theorem p2 : p2_stmt := by
  intro a ha ε hε
  set δ : ℝ := min (a / 2) (ε / 6) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  set K : ℝ := 16 * a ^ 3 + 3 with hKdef
  have hKpos : 0 < K := by positivity
  set B : ℝ := 4 * a ^ 2 * K with hBdef
  have hBpos : 0 < B := by positivity
  refine ⟨δ, hδpos, max 1 (2 * B / ε + 1), lt_max_iff.mpr (Or.inl one_pos), ?_⟩
  intro x y _ hxM hyM
  have hδa : δ ≤ a / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 6 := min_le_right _ _
  have hxlow : a / 2 < x := by
    have := (abs_lt.mp (hxM.trans_le hδa)).1
    linarith
  have hxupp : x < 2 * a := by
    have := (abs_lt.mp (hxM.trans_le hδa)).2
    linarith
  have hxpos : 0 < x := by linarith
  have hM1 : 1 ≤ max 1 (2 * B / ε + 1) := le_max_left _ _
  have hM2 : 2 * B / ε + 1 ≤ max 1 (2 * B / ε + 1) := le_max_right _ _
  have hy1 : 1 < y := lt_of_le_of_lt hM1 hyM
  have hyB : 2 * B / ε < y ^ 2 := by
    have hy := lt_of_le_of_lt hM2 hyM
    nlinarith
  have hden : 0 < x + y ^ 2 := by nlinarith [sq_nonneg y]
  have hy2pos : 0 < y ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have hcub : |2 * x ^ 3 - 3| ≤ K := by
    have habs : |2 * x ^ 3 - 3| ≤ 2 * x ^ 3 + 3 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x ^ 2)]
    have hx3 : x ^ 3 ≤ 8 * a ^ 3 := by nlinarith [sq_nonneg x]
    rw [hKdef]
    linarith
  have hnum : |x ^ 2 * (2 * x ^ 3 - 3)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x), hBdef]
    exact mul_le_mul hx2 hcub (abs_nonneg _) (by positivity)
  have hDgt : (ε / 2) * (2 * B / ε) = B := by
    field_simp
  have hfrac : |x ^ 2 * (2 * x ^ 3 - 3) / (x + y ^ 2)| < ε / 2 := by
    rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    calc |x ^ 2 * (2 * x ^ 3 - 3)| ≤ B := hnum
      _ = (ε / 2) * (2 * B / ε) := hDgt.symm
      _ < (ε / 2) * y ^ 2 := by
          exact mul_lt_mul_of_pos_left hyB (by linarith : (0 : ℝ) < ε / 2)
      _ < (ε / 2) * (x + y ^ 2) := by
          exact mul_lt_mul_of_pos_left (by linarith : y ^ 2 < x + y ^ 2)
            (by linarith : (0 : ℝ) < ε / 2)
  have heq : f (x, y) - 3 * a = 3 * (x - a) + x ^ 2 * (2 * x ^ 3 - 3) / (x + y ^ 2) := by
    simp only [f]
    field_simp
    ring
  rw [heq]
  have hlin : |3 * (x - a)| < ε / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have := abs_add_le (3 * (x - a)) (x ^ 2 * (2 * x ^ 3 - 3) / (x + y ^ 2))
  linarith

end

end awesome_exams.ma102a.midterm.y2021_spring.p2
