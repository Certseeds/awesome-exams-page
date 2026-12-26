module

public import awesome_exams.ma102a.final.y2023_spring.p2.statement
import Mathlib.Tactic.Lemma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p2

public section

/-! # 第 2 题解答 -/

private lemma F21_decomp (p₁ p₂ p₃ p : P2) :
    F21 p₁ p₂ p₃ p =
      F21 p₁ p₂ p₃ (centroid p₁ p₂ p₃) +
        3 * ((p.1 - (centroid p₁ p₂ p₃).1) ^ 2 +
          (p.2 - (centroid p₁ p₂ p₃).2) ^ 2) := by
  unfold F21 centroid sqDist
  ring

theorem p2_1 : p2_1_stmt := by
  intro p₁ p₂ p₃ _
  constructor
  · intro p
    have hdecomp := F21_decomp p₁ p₂ p₃ p
    have hx : 0 ≤ (p.1 - (centroid p₁ p₂ p₃).1) ^ 2 := sq_nonneg _
    have hy : 0 ≤ (p.2 - (centroid p₁ p₂ p₃).2) ^ 2 := sq_nonneg _
    nlinarith [hdecomp, hx, hy]
  · intro p hp
    have hdecomp := F21_decomp p₁ p₂ p₃ p
    have hx : 0 ≤ (p.1 - (centroid p₁ p₂ p₃).1) ^ 2 := sq_nonneg _
    have hy : 0 ≤ (p.2 - (centroid p₁ p₂ p₃).2) ^ 2 := sq_nonneg _
    have hsum : (p.1 - (centroid p₁ p₂ p₃).1) ^ 2 +
        (p.2 - (centroid p₁ p₂ p₃).2) ^ 2 = 0 := by nlinarith [hdecomp, hp]
    have hx0 : (p.1 - (centroid p₁ p₂ p₃).1) ^ 2 = 0 := by nlinarith
    have hy0 : (p.2 - (centroid p₁ p₂ p₃).2) ^ 2 = 0 := by nlinarith
    have hx' : p.1 = (centroid p₁ p₂ p₃).1 := by
      have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx0
      linarith
    have hy' : p.2 = (centroid p₁ p₂ p₃).2 := by
      have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy0
      linarith
    exact Prod.ext hx' hy'

private lemma G22_formula (p : P2) :
    G22 p = 3 * (p.1 ^ 2 + p.2 ^ 2) + 19 / 25 := by
  unfold G22 sqDist ptA22 ptB22 ptC22
  norm_num
  ring

private lemma ellipse22_eq (p : P2) (hp : p ∈ ellipse22) :
    p.1 ^ 2 + 4 * p.2 ^ 2 = 4 := by
  unfold ellipse22 at hp
  have h := congrArg (fun x : ℝ => 4 * x) hp
  norm_num at h ⊢
  linarith

private lemma G22_on_ellipse (p : P2) (hp : p ∈ ellipse22) :
    G22 p = 319 / 25 - 9 * p.2 ^ 2 := by
  have hp4 := ellipse22_eq p hp
  have hx2 : p.1 ^ 2 = 4 * (1 - p.2 ^ 2) := by linarith
  rw [G22_formula, hx2]
  ring

private lemma G22_on_ellipse_bounds (p : P2) (hp : p ∈ ellipse22) :
    94 / 25 ≤ G22 p ∧ G22 p ≤ 319 / 25 := by
  have hp4 := ellipse22_eq p hp
  have hy2_nonneg : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
  have hx2_nonneg : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
  have hy2_le_one : p.2 ^ 2 ≤ 1 := by linarith
  rw [G22_on_ellipse p hp]
  constructor <;> linarith

private lemma G22_eq_max_iff (p : P2) (hp : p ∈ ellipse22) :
    G22 p = 319 / 25 ↔ (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = -2 ∧ p.2 = 0) := by
  have hp4 := ellipse22_eq p hp
  have hformula := G22_on_ellipse p hp
  constructor
  · intro h
    have hy2 : p.2 ^ 2 = 0 := by linarith
    have hy : p.2 = 0 := by
      have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
      exact h1
    have hx2 : p.1 ^ 2 = 4 := by linarith
    have hx : p.1 = 2 ∨ p.1 = -2 := by
      have hsq : p.1 ^ 2 = (2 : ℝ) ^ 2 := by norm_num [hx2]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hx with h2 | hm2
    · left; exact ⟨h2, hy⟩
    · right; exact ⟨hm2, hy⟩
  · intro h
    rw [hformula]
    rcases h with ⟨_, hy⟩ | ⟨_, hy⟩ <;> rw [hy] <;> norm_num

private lemma G22_eq_min_iff (p : P2) (hp : p ∈ ellipse22) :
    G22 p = 94 / 25 ↔ (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = -1) := by
  have hp4 := ellipse22_eq p hp
  have hformula := G22_on_ellipse p hp
  constructor
  · intro h
    have hy2 : p.2 ^ 2 = 1 := by linarith
    have hy : p.2 = 1 ∨ p.2 = -1 := by
      have hsq : p.2 ^ 2 = (1 : ℝ) ^ 2 := by norm_num [hy2]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hx2 : p.1 ^ 2 = 0 := by linarith
    have hx : p.1 = 0 := by
      have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx2
      exact h1
    rcases hy with h1 | hm1
    · left; exact ⟨hx, h1⟩
    · right; exact ⟨hx, hm1⟩
  · intro h
    rw [hformula]
    rcases h with ⟨_, hy⟩ | ⟨_, hy⟩ <;> rw [hy] <;> norm_num

theorem p2_2 : p2_2_stmt := by
  constructor
  · intro p hp
    exact G22_on_ellipse_bounds p hp
  · constructor
    · intro p hp
      exact G22_eq_max_iff p hp
    · intro p hp
      exact G22_eq_min_iff p hp

theorem p2 : p2_stmt := ⟨p2_1, p2_2⟩

end

end awesome_exams.ma102a.final.y2023_spring.p2
