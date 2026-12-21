module

public import awesome_exams.ma127.final.y2020_spring.p8.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p8

public section

private lemma f8_maxPointA : f8 maxPointA8 = 2 * Real.exp (-1) := by
  unfold f8 maxPointA8
  norm_num
  ring

private lemma f8_maxPointB : f8 maxPointB8 = 2 * Real.exp (-1) := by
  unfold f8 maxPointB8
  norm_num
  ring

private lemma f8_minPoint : f8 minPoint8 = 0 := by
  unfold f8 minPoint8
  norm_num

private lemma f8_nonneg (p : ℝ × ℝ) : 0 ≤ f8 p := by
  unfold f8
  have hexp : 0 < Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := Real.exp_pos _
  have hfac : 0 ≤ p.1 ^ 2 + 2 * p.2 ^ 2 := by positivity
  exact mul_nonneg hexp.le hfac

private lemma f8_le_bound (p : ℝ × ℝ) :
    f8 p ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by
  unfold f8
  have hexp : 0 ≤ Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := (Real.exp_pos _).le
  have hfac : p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    nlinarith [sq_nonneg p.1]
  calc
    Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + 2 * p.2 ^ 2)
        ≤ Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (2 * (p.1 ^ 2 + p.2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hfac hexp
    _ = 2 * (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by ring

private lemma s_mul_exp_neg_le (s : ℝ) :
    s * Real.exp (-s) ≤ Real.exp (-1) := by
  have hle : s ≤ Real.exp (s - 1) := by
    have := Real.add_one_le_exp (s - 1)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-s)).le
  have heq : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [heq] at hmul

private lemma exp_eq_one_of_mul_eq {s : ℝ} (hs : s * Real.exp (-s) = Real.exp (-1)) :
    s = 1 := by
  by_contra hne
  have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hstrict : s < Real.exp (s - 1) := by
    have := Real.add_one_lt_exp hne1
    linarith
  have hlt := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (-s))
  have heq : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at hlt
  linarith

theorem p8 : p8_stmt := by
  unfold p8_stmt
  refine ⟨?_, ?_, ?_, f8_maxPointA, f8_maxPointB, f8_minPoint, ?_, ?_, ?_⟩
  · simp [disk8, maxPointA8]
  · simp [disk8, maxPointB8]
  · simp [disk8, minPoint8]
  · intro p hp
    refine ⟨f8_nonneg p, ?_⟩
    have hs_le4 : p.1 ^ 2 + p.2 ^ 2 ≤ 4 := hp
    have hstep := f8_le_bound p
    have hs_bound := s_mul_exp_neg_le (p.1 ^ 2 + p.2 ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hs_bound (by norm_num : (0 : ℝ) ≤ 2)
    calc
      f8 p ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := hstep
      _ = 2 * ((p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) := by ring
      _ ≤ 2 * Real.exp (-1) := h2
  · intro p hp
    constructor
    · intro hfeq
      have hstep := f8_le_bound p
      have hs_bound := s_mul_exp_neg_le (p.1 ^ 2 + p.2 ^ 2)
      have h2 : 2 * (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) ≤
          2 * Real.exp (-1) := by
        calc
          2 * (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
              = 2 * ((p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) := by ring
          _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left hs_bound (by norm_num)
      have heq_bound : 2 * (p.1 ^ 2 + p.2 ^ 2) *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) = 2 * Real.exp (-1) :=
        le_antisymm h2 (by linarith)
      have hse : (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) = Real.exp (-1) := by
        linarith
      have hs_eq : p.1 ^ 2 + p.2 ^ 2 = 1 := exp_eq_one_of_mul_eq hse
      have hf : Real.exp (-1) * (1 + p.2 ^ 2) = 2 * Real.exp (-1) := by
        have h := hfeq
        unfold f8 at h
        rw [hs_eq] at h
        have hfac : p.1 ^ 2 + 2 * p.2 ^ 2 = 1 + p.2 ^ 2 := by nlinarith
        rw [hfac] at h
        simpa using h
      have ht_eq : p.2 ^ 2 = 1 := by
        have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
        have h' : Real.exp (-1) * (1 + p.2 ^ 2) = Real.exp (-1) * 2 := by linarith
        have h1 := mul_left_cancel₀ hexp_ne h'
        linarith
      have hy : p.2 = 1 ∨ p.2 = -1 := sq_eq_one_iff.mp ht_eq
      have hx2 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1]
      have hx : p.1 = 0 := sq_eq_zero_iff.mp hx2
      rcases hy with hy | hy
      · left
        ext <;> simp [maxPointA8, hx, hy]
      · right
        ext <;> simp [maxPointB8, hx, hy]
    · intro hpAB
      rcases hpAB with rfl | rfl
      · exact f8_maxPointA
      · exact f8_maxPointB
  · intro p hp
    constructor
    · intro hf0
      have hfac0 : p.1 ^ 2 + 2 * p.2 ^ 2 = 0 := by
        have h := hf0
        unfold f8 at h
        rcases mul_eq_zero.mp h with hexp | hfac
        · exact absurd hexp (Real.exp_pos _).ne'
        · exact hfac
      have hy2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hx2 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hx : p.1 = 0 := sq_eq_zero_iff.mp hx2
      have hy : p.2 = 0 := sq_eq_zero_iff.mp hy2
      ext <;> simp [minPoint8, hx, hy]
    · intro hpmin
      rw [hpmin]
      exact f8_minPoint

end

end awesome_exams.ma127.final.y2020_spring.p8
