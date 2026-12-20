module

public import awesome_exams.ma103.final.y2023_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p6

open scoped Matrix

public section

private lemma isSymm_matA6 (lam : ℝ) : Matrix.IsSymm (matA6 lam) := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matA6]

private lemma quadForm_matA6 (lam : ℝ) (x : Fin 3 → ℝ) :
    quadForm (matA6 lam) x = f6 lam x := by
  unfold quadForm f6
  simp [matA6, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem p6_a : p6_a_stmt := by
  intro lam
  exact ⟨isSymm_matA6 lam, quadForm_matA6 lam⟩

theorem p6_b : p6_b_stmt := by
  intro lam
  constructor
  · intro hneg
    have hlt3 : lam < 3 := by
      have h := hneg.2 ![1, 0, 0] (by
        intro h0
        have h1 := congrFun h0 0
        simp at h1)
      rw [quadForm_matA6] at h
      have hf : f6 lam ![1, 0, 0] = lam - 3 := by
        unfold f6
        simp
      rw [hf] at h
      linarith
    have hden_ne : lam - 3 ≠ 0 := by linarith
    let y : Fin 3 → ℝ := ![-2 / (lam - 3), 1, 0]
    have hy_ne : y ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp [y] at h1
    have hy_neg := hneg.2 y hy_ne
    rw [quadForm_matA6] at hy_neg
    have hcalc : f6 lam y = ((lam - 4) * (lam + 1)) / (lam - 3) := by
      unfold f6
      simp [y]
      field_simp [hden_ne]
      ring
    rw [hcalc] at hy_neg
    have hnum_pos : 0 < (lam - 4) * (lam + 1) := by
      rcases div_neg_iff.mp hy_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact hnum
      · linarith
    by_contra h
    push Not at h
    have hprod_le : (lam - 4) * (lam + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · intro hlam
    constructor
    · exact isSymm_matA6 lam
    · intro x hx_ne
      rw [quadForm_matA6]
      let δ : ℝ := 3 - lam
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let A : ℝ := δ * x 0 - 2 * x 1
      let p : ℝ := -((3 - lam) * lam + 4)
      let q : ℝ := -((3 - lam) * (lam - 1))
      have hp : 0 < p := by
        dsimp [p]
        rw [show -((3 - lam) * lam + 4) = (lam - 4) * (lam + 1) by ring]
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hq : 0 < q := by
        dsimp [q]
        rw [show -((3 - lam) * (lam - 1)) = (3 - lam) * (1 - lam) by ring]
        exact mul_pos hδ (by linarith)
      have hiden : δ * f6 lam x = -(A ^ 2 + p * x 1 ^ 2 + q * x 2 ^ 2) := by
        unfold f6
        dsimp [δ, A, p, q]
        ring
      have hSpos : 0 < A ^ 2 + p * x 1 ^ 2 + q * x 2 ^ 2 := by
        by_cases hx1 : x 1 = 0
        · by_cases hx2 : x 2 = 0
          · have hx0 : x 0 ≠ 0 := by
              intro hx0
              apply hx_ne
              funext i
              fin_cases i <;> simp [hx0, hx1, hx2]
            have hA_ne : A ≠ 0 := by
              dsimp [A]
              rw [hx1, mul_zero, sub_zero]
              exact mul_ne_zero (ne_of_gt hδ) hx0
            have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
            have hx1sq : x 1 ^ 2 = 0 := by rw [hx1]; ring
            have hx2sq : x 2 ^ 2 = 0 := by rw [hx2]; ring
            rw [hx1sq, hx2sq]
            simpa using hA2
          · have hx2pos : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hx2
            have hqterm : 0 < q * x 2 ^ 2 := mul_pos hq hx2pos
            have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
            have hpterm : 0 ≤ p * x 1 ^ 2 := by rw [hx1]; simp
            linarith
        · have hx1pos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
          have hpterm : 0 < p * x 1 ^ 2 := mul_pos hp hx1pos
          have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
          have hqterm : 0 ≤ q * x 2 ^ 2 := mul_nonneg (le_of_lt hq) (sq_nonneg _)
          linarith
      have hmulneg : δ * f6 lam x < 0 := by
        rw [hiden]
        linarith
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ δ * f6 lam x := mul_nonneg (le_of_lt hδ) hle
      linarith

theorem p6 : p6_stmt := ⟨p6_a, p6_b⟩

end

end awesome_exams.ma103.final.y2023_fall.p6
