module

public import awesome_exams.ma103.midterm.y2020_unknown.p7.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p7

open scoped Matrix

public section

private lemma rotA_cube : rotA ^ 3 = -1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  rw [h3, pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [hs, hs3] <;> ring

set_option linter.dupNamespace false in
theorem p7_1 : p7_1_stmt := by
  refine ⟨?_, ?_⟩
  · intro x y
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotA] <;> ring
  · have h3 : rotA ^ 3 = -1 := rotA_cube
    have h6 : rotA ^ 6 = 1 := by
      calc rotA ^ 6 = (rotA ^ 3) ^ 2 := pow_mul rotA 3 2
        _ = 1 := by rw [h3]; simp
    have h4 : rotA ^ 4 = -rotA := by
      have h41 : (4 : ℕ) = 3 + 1 := rfl
      rw [h41, pow_add, h3]
      simp
    have h2020 : (2020 : ℕ) = 6 * 336 + 4 := rfl
    rw [h2020, pow_add, pow_mul, h6, one_pow, one_mul, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotA] <;> ring

set_option linter.dupNamespace false in
theorem p7_2 : p7_2_stmt := by
  have hmul : ∀ (x : Fin 3 → ℝ) (i : Fin 3), (matM *ᵥ x) i =
      matM i 0 * x 0 + matM i 1 * x 1 + matM i 2 * x 2 := by
    intro x i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [matM, Matrix.det_fin_three]
  · ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx2, rfl⟩
      simp only [hmul]
      norm_num [matM]
      linarith [hx2]
    · intro hy
      refine ⟨![-y 0 / 3 - 5 * y 1 / 6, -y 1 / 2, 0], ?_, ?_⟩
      · simp
      · ext i
        fin_cases i <;> simp only [hmul] <;> norm_num [matM] <;> linarith [hy]
  · ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      simp only [hmul]
      norm_num [matM]
      linarith [hx0]
    · intro hy
      refine ⟨![0, y 0 / 12 - 7 * y 1 / 24, -y 0 / 12 - 5 * y 1 / 24], ?_, ?_⟩
      · simp
      · ext i
        fin_cases i <;> simp only [hmul] <;> norm_num [matM] <;> linarith [hy]
  · ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      simp only [hmul]
      norm_num [matM]
      linarith [hx1]
    · intro hy
      refine ⟨![-y 0 / 3 + 7 * y 1 / 6, 0, -y 1 / 2], ?_, ?_⟩
      · simp
      · ext i
        fin_cases i <;> simp only [hmul] <;> norm_num [matM] <;> linarith [hy]

set_option linter.dupNamespace false in
theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma103.midterm.y2020_unknown.p7
