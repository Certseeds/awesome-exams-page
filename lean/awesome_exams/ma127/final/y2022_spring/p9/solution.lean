module

public import awesome_exams.ma127.final.y2022_spring.p9.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p9

public section

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private lemma mem_region9_max1 : pt9_max1 ∈ region9 := by
  unfold region9 pt9_max1
  change (2 / Real.sqrt 5) ^ 2 + (1 / Real.sqrt 5) ^ 2 ≤ 1
  rw [div_pow, div_pow, sqrt5_sq]
  norm_num

private lemma mem_region9_max2 : pt9_max2 ∈ region9 := by
  unfold region9 pt9_max2
  change (-2 / Real.sqrt 5) ^ 2 + (-1 / Real.sqrt 5) ^ 2 ≤ 1
  rw [div_pow, div_pow, sqrt5_sq]
  norm_num

private lemma mem_region9_min1 : pt9_min1 ∈ region9 := by
  unfold region9 pt9_min1
  change (-1 / Real.sqrt 5) ^ 2 + (2 / Real.sqrt 5) ^ 2 ≤ 1
  rw [div_pow, div_pow, sqrt5_sq]
  norm_num

private lemma mem_region9_min2 : pt9_min2 ∈ region9 := by
  unfold region9 pt9_min2
  change (1 / Real.sqrt 5) ^ 2 + (-2 / Real.sqrt 5) ^ 2 ≤ 1
  rw [div_pow, div_pow, sqrt5_sq]
  norm_num

private lemma f9_max1 : f9 pt9_max1 = 4 := by
  unfold f9 pt9_max1
  field_simp [sqrt5_ne_zero]
  nlinarith [sqrt5_sq]

private lemma f9_max2 : f9 pt9_max2 = 4 := by
  unfold f9 pt9_max2
  field_simp [sqrt5_ne_zero]
  nlinarith [sqrt5_sq]

private lemma f9_min1 : f9 pt9_min1 = -1 := by
  unfold f9 pt9_min1
  field_simp [sqrt5_ne_zero]
  nlinarith [sqrt5_sq]

private lemma f9_min2 : f9 pt9_min2 = -1 := by
  unfold f9 pt9_min2
  field_simp [sqrt5_ne_zero]
  nlinarith [sqrt5_sq]

theorem p9 : p9_stmt := by
  refine ⟨?_, mem_region9_max1, mem_region9_max2, mem_region9_min1, mem_region9_min2,
    f9_max1, f9_max2, f9_min1, f9_min2, ?_, ?_⟩
  · intro p hp
    have hq : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by simpa [region9] using hp
    have hupper : f9 p = 4 * (p.1 ^ 2 + p.2 ^ 2) - (p.1 - 2 * p.2) ^ 2 := by
      unfold f9
      ring
    have hlower : f9 p = (2 * p.1 + p.2) ^ 2 - (p.1 ^ 2 + p.2 ^ 2) := by
      unfold f9
      ring
    constructor
    · rw [hlower]
      nlinarith [sq_nonneg (2 * p.1 + p.2)]
    · rw [hupper]
      nlinarith [sq_nonneg (p.1 - 2 * p.2)]
  · intro p hp hf
    have hq : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by simpa [region9] using hp
    have hid : 4 - f9 p = 4 * (1 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - 2 * p.2) ^ 2 := by
      unfold f9
      ring
    have hzero : 4 * (1 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - 2 * p.2) ^ 2 = 0 := by
      rw [← hid, hf]
      norm_num
    have hqeq : p.1 ^ 2 + p.2 ^ 2 = 1 := by
      nlinarith [sq_nonneg (p.1 - 2 * p.2)]
    have hlin : p.1 = 2 * p.2 := by
      nlinarith [sq_nonneg (p.1 - 2 * p.2)]
    have hp2sq : p.2 ^ 2 = (1 / Real.sqrt 5) ^ 2 := by
      rw [div_pow, sqrt5_sq]
      rw [hlin] at hqeq
      norm_num at hqeq ⊢
      nlinarith
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hp2sq
    rcases hcases with hp2 | hp2
    · left
      ext
      · simp only [pt9_max1]
        rw [hlin, hp2]
        field_simp
      · simp only [pt9_max1]
        exact hp2
    · right
      ext
      · simp only [pt9_max2]
        rw [hlin, hp2]
        field_simp
      · simp only [pt9_max2]
        rw [hp2]
        ring
  · intro p hp hf
    have hq : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by simpa [region9] using hp
    have hid : f9 p + 1 = (2 * p.1 + p.2) ^ 2 + (1 - (p.1 ^ 2 + p.2 ^ 2)) := by
      unfold f9
      ring
    have hzero : (2 * p.1 + p.2) ^ 2 + (1 - (p.1 ^ 2 + p.2 ^ 2)) = 0 := by
      rw [← hid, hf]
      norm_num
    have hqeq : p.1 ^ 2 + p.2 ^ 2 = 1 := by
      nlinarith [sq_nonneg (2 * p.1 + p.2)]
    have hlin : 2 * p.1 + p.2 = 0 := by
      nlinarith [sq_nonneg (2 * p.1 + p.2)]
    have hp1sq : p.1 ^ 2 = (1 / Real.sqrt 5) ^ 2 := by
      rw [div_pow, sqrt5_sq]
      have hp2 : p.2 = -2 * p.1 := by linarith
      rw [hp2] at hqeq
      norm_num at hqeq ⊢
      nlinarith
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hp1sq
    rcases hcases with hp1 | hp1
    · right
      ext
      · simp only [pt9_min2]
        exact hp1
      · simp only [pt9_min2]
        rw [show p.2 = -2 * p.1 by linarith, hp1]
        field_simp
    · left
      ext
      · simp only [pt9_min1]
        rw [hp1]
        ring
      · simp only [pt9_min1]
        rw [show p.2 = -2 * p.1 by linarith, hp1]
        field_simp

end

end awesome_exams.ma127.final.y2022_spring.p9
