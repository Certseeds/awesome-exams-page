module

public import awesome_exams.ma103.final.y2022_fall.p3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p3

open scoped Matrix

public section

private lemma submatrix_shift1 (k : ℕ) (a : ℝ) :
    (An (k + 2) a).submatrix (Fin.succ : Fin (k + 1) → Fin (k + 2))
      (Fin.succ : Fin (k + 1) → Fin (k + 2)) = An (k + 1) a := by
  ext i j
  simp only [Matrix.submatrix_apply, An, Fin.succ_inj, Fin.val_succ]
  have hcond : (((i : ℕ) + 1) + 1 = (j : ℕ) + 1 ∨ ((j : ℕ) + 1) + 1 = (i : ℕ) + 1) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
  simp only [hcond]

private lemma submatrix_shift2 (k : ℕ) (a : ℝ) :
    (An (k + 2) a).submatrix (fun i : Fin k => (Fin.succ (Fin.succ i)))
      (fun j : Fin k => (Fin.succ (Fin.succ j))) = An k a := by
  ext i j
  simp only [Matrix.submatrix_apply, An, Fin.succ_inj, Fin.val_succ]
  have hcond : (((i : ℕ) + 1) + 1 + 1 = ((j : ℕ) + 1) + 1 ∨
      ((j : ℕ) + 1) + 1 + 1 = ((i : ℕ) + 1) + 1) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
  simp only [hcond]

private lemma An_00 (k : ℕ) (a : ℝ) : An (k + 2) a 0 0 = 1 := by
  simp [An]

private lemma An_01 (k : ℕ) (a : ℝ) : An (k + 2) a 0 1 = -a := by
  simp [An]

private lemma An_10 (k : ℕ) (a : ℝ) : An (k + 2) a 1 0 = -a := by
  simp [An]

private lemma An_zero_succ_succ (k : ℕ) (a : ℝ) (j : Fin k) :
    An (k + 2) a 0 (Fin.succ (Fin.succ j)) = 0 := by
  have hne : ¬ ((0 : Fin (k + 2)) = Fin.succ (Fin.succ j)) :=
    Ne.symm (Fin.succ_ne_zero (Fin.succ j))
  simp [An, hne]

private lemma An_succ_succ_zero (k : ℕ) (a : ℝ) (j : Fin k) :
    An (k + 2) a (Fin.succ (Fin.succ j)) 0 = 0 := by
  have hne : ¬ (Fin.succ (Fin.succ j) = (0 : Fin (k + 2))) :=
    Fin.succ_ne_zero (Fin.succ j)
  simp [An, hne]

private lemma succAbove_one_zero (k : ℕ) :
    (1 : Fin (k + 2)).succAbove (0 : Fin (k + 1)) = 0 := by
  have h := Fin.succAbove_of_castSucc_lt (p := (1 : Fin (k + 2))) (i := (0 : Fin (k + 1)))
    (by norm_num)
  simp

private lemma succAbove_one_succ (k : ℕ) (j : Fin k) :
    (1 : Fin (k + 2)).succAbove (Fin.succ j) = Fin.succ (Fin.succ j) := by
  simp

private lemma detAn_step (k : ℕ) (a : ℝ) :
    detAn (k + 2) a = detAn (k + 1) a - a ^ 2 * detAn k a := by
  simp only [detAn]
  let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := An (k + 2) a
  have hrow := Matrix.det_succ_row_zero A
  change (An (k + 2) a).det =
    (An (k+1) a).det - a ^ 2 * (An k a).det
  rw [show (An (k+2) a) = A from rfl, hrow]
  rw [Fin.sum_univ_succ]
  -- j=0 term
  have hterm0 : (-1 : ℝ) ^ ((0 : Fin (k + 2)) : ℕ) * A 0 0 *
      (A.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det = (An (k + 1) a).det := by
    rw [Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have hsub : A.submatrix (Fin.succ : Fin (k + 1) → Fin (k + 2))
        (Fin.succ : Fin (k + 1) → Fin (k + 2)) = An (k + 1) a := by
      exact submatrix_shift1 k a
    rw [show A 0 0 = 1 from An_00 k a, hsub]
    simp
  rw [hterm0]
  -- second sum over i : Fin (k+1)
  rw [Fin.sum_univ_succ]
  have hterm1 : (-1 : ℝ) ^ (((0 : Fin (k + 1)).succ : Fin (k + 2)) : ℕ) * A 0 (Fin.succ 0) *
      (A.submatrix Fin.succ ((Fin.succ (0 : Fin (k + 1)) : Fin (k + 2))).succAbove).det =
      -a ^ 2 * (An k a).det := by
    have h1 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)) = 1 := by simp
    rw [h1]
    -- det of B
    have hBdet : (A.submatrix (Fin.succ : Fin (k + 1) → Fin (k + 2))
        ((1 : Fin (k + 2)).succAbove)).det = -a * (An k a).det := by
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        A.submatrix (Fin.succ : Fin (k + 1) → Fin (k + 2)) ((1 : Fin (k + 2)).succAbove)
      have hcol := Matrix.det_succ_column_zero B
      change B.det = -a * (An k a).det
      rw [hcol]
      rw [Fin.sum_univ_succ]
      have hB0 : (-1 : ℝ) ^ ((0 : Fin (k + 1)) : ℕ) * B 0 0 *
          (B.submatrix (0 : Fin (k + 1)).succAbove Fin.succ).det = -a * (An k a).det := by
        simp only [Fin.val_zero, pow_zero, one_mul]
        have hB00 : B 0 0 = -a := by
          simp only [B, Matrix.submatrix_apply]
          have h0 := succAbove_one_zero k
          rw [h0]
          have hs0 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)) = 1 := by simp
          rw [hs0]
          exact An_10 k a
        have hBsub : B.submatrix (Fin.succ : Fin k → Fin (k + 1))
            (Fin.succ : Fin k → Fin (k + 1)) = An k a := by
          simp only [B, Matrix.submatrix_submatrix]
          have hrowmap : (Fin.succ : Fin (k + 1) → Fin (k + 2)) ∘
              (Fin.succ : Fin k → Fin (k + 1)) = fun i : Fin k => Fin.succ (Fin.succ i) := rfl
          have hcolmap : ((1 : Fin (k + 2)).succAbove ∘
              (Fin.succ : Fin k → Fin (k + 1))) = fun j : Fin k => Fin.succ (Fin.succ j) := by
            funext j
            exact succAbove_one_succ k j
          rw [hrowmap, hcolmap]
          exact submatrix_shift2 k a
        rw [show (0 : Fin (k + 1)).succAbove = (Fin.succ : Fin k → Fin (k + 1)) from
          Fin.succAbove_zero]
        rw [hB00, hBsub]
      rw [hB0]
      -- remaining sum over j : Fin k is zero
      have hrem : (∑ j : Fin k, (-1 : ℝ) ^ ((Fin.succ j : Fin (k + 1)) : ℕ) *
          B (Fin.succ j) 0 *
          (B.submatrix (Fin.succ j).succAbove Fin.succ).det) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hBj : B (Fin.succ j) 0 = 0 := by
          simp only [B, Matrix.submatrix_apply]
          rw [succAbove_one_zero k]
          exact An_succ_succ_zero k a j
        simp [hBj]
      rw [hrem, add_zero]
    have hA01 : A 0 (1 : Fin (k + 2)) = -a := An_01 k a
    have hsign : (-1 : ℝ) ^ ((1 : Fin (k + 2)) : ℕ) = -1 := by norm_num
    change ((-1 : ℝ) ^ ((1 : Fin (k + 2)) : ℕ)) * A 0 1 *
      (A.submatrix Fin.succ ((1 : Fin (k + 2)).succAbove)).det = -a ^ 2 * (An k a).det
    rw [hsign, hA01]
    have hBdet' : (A.submatrix Fin.succ ((1 : Fin (k + 2)).succAbove)).det =
        -a * (An k a).det := hBdet
    rw [hBdet']
    ring
  -- rewrite original sum after splittings
  rw [hterm1]
  have hrem : (∑ j : Fin k, (-1 : ℝ) ^ (((Fin.succ j : Fin (k + 1)).succ : Fin (k + 2)) : ℕ) *
      A 0 ((Fin.succ j : Fin (k + 1)).succ) *
      (A.submatrix Fin.succ ((Fin.succ j : Fin (k + 1)).succ).succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hz : A 0 (Fin.succ (Fin.succ j)) = 0 := An_zero_succ_succ k a j
    simp [hz]
  rw [hrem, add_zero]
  ring


private lemma An_zero_a (n : ℕ) : An n 0 = 1 := by
  ext i j
  simp [An, Matrix.one_apply]

private lemma detAn_zero_a (n : ℕ) : detAn n 0 = 1 := by
  rw [detAn, An_zero_a, Matrix.det_one]

private lemma detAn_one (a : ℝ) : detAn 1 a = 1 := by
  simp [detAn, An]

private lemma detAn_two (a : ℝ) : detAn 2 a = 1 - a ^ 2 := by
  simp [detAn, An, Matrix.det_fin_two]
  ring

private lemma detAn_three (a : ℝ) : detAn 3 a = 1 - 2 * a ^ 2 := by
  have h := detAn_step 1 a
  rw [show (1 + 2 : ℕ) = 3 by norm_num, detAn_two, detAn_one] at h
  rw [h]
  ring

private lemma detAn_four (a : ℝ) : detAn 4 a = 1 - 3 * a ^ 2 + a ^ 4 := by
  have h := detAn_step 2 a
  rw [show (2 + 2 : ℕ) = 4 by norm_num, show (2 + 1 : ℕ) = 3 by norm_num,
    detAn_three, detAn_two] at h
  rw [h]
  ring

theorem p3_a : p3_a_stmt := by
  intro a b c
  unfold IsRecurrenceConstants
  constructor
  · intro h
    by_cases ha : a = 0
    · left
      refine ⟨ha, ?_⟩
      subst ha
      have h3 := h 3 (by norm_num)
      rw [detAn_zero_a 3, detAn_zero_a 2, detAn_zero_a 1] at h3
      linarith
    · right
      have h3 := h 3 (by norm_num)
      have h4 := h 4 (by norm_num)
      rw [detAn_three, detAn_two, detAn_one] at h3
      rw [detAn_four, detAn_three, detAn_two] at h4
      have hb : b = 1 := by
        have hfac : (b - 1) * a ^ 4 = 0 := by
          linear_combination h4 - (1 - a ^ 2) * h3
        have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
        have hb0 := (mul_eq_zero.mp hfac).resolve_right ha4
        linarith
      have hc : c = -a ^ 2 := by
        rw [hb] at h3
        linarith
      exact ⟨ha, hb, hc⟩
  · rintro (⟨ha, hbc⟩ | ⟨ha, hb, hc⟩)
    · intro n hn
      subst ha
      rw [detAn_zero_a n, detAn_zero_a (n - 1), detAn_zero_a (n - 2)]
      rw [mul_one, mul_one]
      linarith
    · intro n hn
      have hstep := detAn_step (n - 2) a
      rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hstep
      rw [hstep, hb, hc]
      ring

theorem p3_b : p3_b_stmt := by
  intro a
  unfold IsTransitionMatrix
  intro n hn
  have hstep := detAn_step (n - 2) a
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hstep
  have hsub : n - 1 - 1 = n - 2 := by omega
  ext i
  fin_cases i
  · calc
      (transitionMat a *ᵥ xvec (n - 1) a) 0
          = detAn (n - 1) a - a ^ 2 * detAn (n - 2) a := by
            simp only [transitionMat, xvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsub,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.isValue]
            ring
      _ = detAn n a := hstep.symm
      _ = xvec n a 0 := rfl
  · simp [transitionMat, xvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsub]

theorem p3_c : p3_c_stmt := by
  intro a n ha n3
  let F : ℕ → ℝ := fun m => ((3 : ℝ) ^ (m + 1) - 1) / (2 : ℝ) ^ (2 * m + 1)
  have hF_rec : ∀ k : ℕ,
      F (k + 2) = F (k + 1) - (3 / 16) * F k := by
    intro k
    simp only [F]
    have h1 : (3 : ℝ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    have h2 : (3 : ℝ) ^ (k + 3) = 3 ^ (k + 2) * 3 := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
    have h3 : (2 : ℝ) ^ (2 * (k + 2) + 1) = 2 ^ (2 * k + 1) * 16 := by
      rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by omega, pow_add]
      norm_num
    have h4 : (2 : ℝ) ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      norm_num
    have h2ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h1, h2, h3, h4]
    field_simp [h2ne]
    ring
  have hmain : ∀ m : ℕ, 1 ≤ m → detAn m a = F m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hlt : m < 3
      · interval_cases m
        · norm_num [F, detAn_one]
        · rw [detAn_two, ha]
          norm_num [F]
      · have hstep := detAn_step (m - 2) a
        rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at hstep
        rw [hstep, ih (m - 1) (by omega) (by omega), ih (m - 2) (by omega) (by omega)]
        have hm_eq : m = (m - 2) + 2 := by omega
        have hm1_eq : m - 1 = (m - 2) + 1 := by omega
        rw [hm1_eq]
        conv_rhs => rw [hm_eq, hF_rec (m - 2)]
        rw [ha]
  exact hmain n (by omega)

theorem p3 : p3_stmt := ⟨p3_a, p3_b, p3_c⟩

end

end awesome_exams.ma103.final.y2022_fall.p3
