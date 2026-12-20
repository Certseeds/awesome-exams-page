module

public import awesome_exams.ma103.final.y2023_fall.p2_1.statement
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p2_1

open scoped Matrix
open Polynomial

public section

private lemma dotSelf_pos {n : ℕ} (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < dotSelf u := by
  classical
  unfold dotSelf
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ i, ?_⟩
  · intro j _
    exact mul_self_nonneg (u j)
  · exact mul_self_pos.mpr hi

private lemma charpoly_matA {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    (matA u).charpoly =
      (X - C (1 + dotSelf u)) * (X - C (1 : ℝ)) ^ (n - 1) := by
  classical
  unfold matA
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u with hM
  have hAeq : (1 + M : Matrix (Fin n) (Fin n) ℝ) = M - Matrix.scalar (Fin n) (-1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply, add_comm]
    · simp [Matrix.scalar_apply, hij]
  rw [hAeq, Matrix.charpoly_sub_scalar]
  have hMchar : M.charpoly =
      (X : Polynomial ℝ) ^ Fintype.card (Fin n) -
        (dotSelf u) • (X : Polynomial ℝ) ^ (Fintype.card (Fin n) - 1) := by
    rw [hM, Matrix.charpoly_vecMulVec]
    rfl
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hMchar, hcard]
  have hcomp : (X + C (-1 : ℝ) : Polynomial ℝ) = X - C (1 : ℝ) := by
    have hcneg : (C (-1 : ℝ) : Polynomial ℝ) = - C (1 : ℝ) := by simp
    rw [hcneg, sub_eq_add_neg]
  rw [hcomp]
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.smul_comp]
    have h1 : (X - C (1 : ℝ) : Polynomial ℝ) ^ (n + 1) =
        (X - C (1 : ℝ)) ^ n * (X - C (1 : ℝ)) := by rw [pow_succ]
    have h2 : (dotSelf u) • (X - C (1 : ℝ) : Polynomial ℝ) ^ n =
        C (dotSelf u) * (X - C (1 : ℝ)) ^ n := by
      rw [smul_eq_C_mul]
    rw [h1, h2]
    have hcomm :
        (X - C (1 : ℝ) : Polynomial ℝ) ^ n * (X - C (1 : ℝ)) -
            C (dotSelf u) * (X - C (1 : ℝ)) ^ n =
          (X - C (1 + dotSelf u)) * (X - C (1 : ℝ)) ^ n := by
      have hsub : (X - C (1 : ℝ) : Polynomial ℝ) - C (dotSelf u) =
          X - C (1 + dotSelf u) := by
        rw [C_add]
        ring
      calc
        (X - C (1 : ℝ) : Polynomial ℝ) ^ n * (X - C (1 : ℝ)) -
            C (dotSelf u) * (X - C (1 : ℝ)) ^ n
            = (X - C (1 : ℝ)) ^ n *
                ((X - C (1 : ℝ)) - C (dotSelf u)) := by ring
        _ = (X - C (1 + dotSelf u)) * (X - C (1 : ℝ)) ^ n := by
          rw [hsub]
          ring
    exact hcomm

private lemma charpoly_ne_zero {n : ℕ} (u : Fin n → ℝ) :
    (matA u).charpoly ≠ 0 :=
  (Matrix.charpoly_monic (matA u)).ne_zero

theorem p2_1 : p2_1_stmt := by
  intro n u hu
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    exact hu (by funext i; exact Fin.elim0 i)
  have hpos : 0 < dotSelf u := dotSelf_pos u hu
  have hne1 : (1 + dotSelf u) ≠ 1 := by linarith
  have hchar := charpoly_matA hn u
  have hchar_ne : (matA u).charpoly ≠ 0 := charpoly_ne_zero u
  have hp1_ne : (X - C (1 : ℝ) : Polynomial ℝ) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero (1 : ℝ)
  have hpow_ne : (X - C (1 : ℝ) : Polynomial ℝ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ hp1_ne
  have hq1_ne : (X - C (1 + dotSelf u) : Polynomial ℝ) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero (1 + dotSelf u)
  have hfactor_ne : (X - C (1 + dotSelf u) : Polynomial ℝ) *
      (X - C (1 : ℝ)) ^ (n - 1) ≠ 0 := mul_ne_zero hq1_ne hpow_ne
  -- algebraic multiplicities
  have hmult1 : algMult (matA u) (1 + dotSelf u) = 1 := by
    unfold algMult
    rw [hchar, (mul_comm (X - C (1 + dotSelf u) : Polynomial ℝ)
      ((X - C (1 : ℝ)) ^ (n - 1)))]
    have hroot0 : ((X - C (1 : ℝ) : Polynomial ℝ) ^ (n - 1)).rootMultiplicity
        (1 + dotSelf u) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (by linarith)
    have hpow1 : (X - C (1 + dotSelf u) : Polynomial ℝ) =
        (X - C (1 + dotSelf u)) ^ 1 := (pow_one _).symm
    rw [hpow1, Polynomial.rootMultiplicity_mul_X_sub_C_pow hpow_ne, hroot0]
  have hmult2 : algMult (matA u) (1 : ℝ) = n - 1 := by
    unfold algMult
    rw [hchar]
    have hq_eval_ne : (X - C (1 + dotSelf u) : Polynomial ℝ).eval (1 : ℝ) ≠ 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      linarith
    have hroot0 : (X - C (1 + dotSelf u) : Polynomial ℝ).rootMultiplicity
        (1 : ℝ) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      rw [Polynomial.IsRoot]
      exact hq_eval_ne
    rw [Polynomial.rootMultiplicity_mul_X_sub_C_pow hq1_ne, hroot0]
    simp
  -- roots are exactly the two values
  have hroots : ∀ a : ℝ, a ∈ (matA u).charpoly.roots →
      a = 1 + dotSelf u ∨ a = 1 := by
    intro a ha
    have hroot : (matA u).charpoly.eval a = 0 := by
      have h := Polynomial.isRoot_of_mem_roots ha
      simpa [Polynomial.IsRoot] using h
    rw [hchar] at hroot
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow] at hroot
    rcases mul_eq_zero.mp hroot with h1 | h2
    · left
      linarith
    · right
      have : a - 1 = 0 := eq_zero_of_pow_eq_zero h2
      linarith
  exact ⟨hchar, hmult1, hmult2, hroots⟩

end

end awesome_exams.ma103.final.y2023_fall.p2_1
