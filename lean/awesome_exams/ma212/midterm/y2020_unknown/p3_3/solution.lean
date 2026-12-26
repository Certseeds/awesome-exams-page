module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_3

open MeasureTheory

@[expose] public section

private lemma integral_kx (k : ℝ) :
    (∫ x in (0 : ℝ)..1, k * x * (1 - x)) = k / 6 := by
  have hcongr : (∫ x in (0 : ℝ)..1, k * x * (1 - x)) =
      ∫ x in (0 : ℝ)..1, (k * x ^ 1 - k * x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ => k * x ^ 1)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun x : ℝ => k * x ^ 2)).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := (0 : ℝ)) (b := 1) 1, integral_pow (a := (0 : ℝ)) (b := 1) 2]
  norm_num
  ring

private lemma integral_poly :
    (∫ x in (0 : ℝ)..3, 2 * x * (3 - x) / 9) = 1 := by
  have hcongr : (∫ x in (0 : ℝ)..3, 2 * x * (3 - x) / 9) =
      ∫ x in (0 : ℝ)..3, ((2 / 9 : ℝ) * (3 * x ^ 1) - (2 / 9 : ℝ) * x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ => (2 / 9 : ℝ) * (3 * x ^ 1))).intervalIntegrable 0 3)
    ((by fun_prop : Continuous (fun x : ℝ => (2 / 9 : ℝ) * x ^ 2)).intervalIntegrable 0 3)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow (a := (0 : ℝ)) (b := 3) 1, integral_pow (a := (0 : ℝ)) (b := 3) 2]
  norm_num

theorem p3_3_1 : p3_3_1_stmt := by
  intro k hk
  rw [integral_kx k] at hk
  field_simp at hk
  linarith

theorem p3_3_2 : p3_3_2_stmt := by
  have h_in : ∀ y : ℝ, 0 < y → y < 3 → fY33 y = 2 * y * (3 - y) / 9 := by
    intro y h0 h3
    unfold fY33 fX33
    have hinside : 0 < y ∧ y < 3 := ⟨h0, h3⟩
    rw [ite_eq_left hinside]
    have hx : 0 < 1 - y / 3 ∧ 1 - y / 3 < 1 := by constructor <;> linarith
    rw [ite_eq_left hx]
    field_simp
    ring
  have h_out : ∀ y : ℝ, y ≤ 0 ∨ 3 ≤ y → fY33 y = 0 := by
    intro y hy
    unfold fY33
    have hnot : ¬ (0 < y ∧ y < 3) := by
      rintro ⟨h1, h2⟩
      rcases hy with h | h <;> linarith
    simp [hnot]
  have heq : (∫ y in (0 : ℝ)..3, fY33 y) =
      ∫ y in (0 : ℝ)..3, 2 * y * (3 - y) / 9 := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : 0 ≤ y ∧ y ≤ 3 := by
      have : Set.uIcc (0 : ℝ) 3 = Set.Icc 0 3 := Set.uIcc_of_le (by norm_num)
      rw [this] at hy
      exact hy
    by_cases h0y : 0 < y
    · by_cases h3y : y < 3
      · exact h_in y h0y h3y
      · have hy3 : y = 3 := le_antisymm hy'.2 (le_of_not_gt h3y)
        subst hy3
        rw [h_out 3 (Or.inr le_rfl)]
        norm_num
    · have hy0 : y = 0 := le_antisymm (le_of_not_gt h0y) hy'.1
      subst hy0
      rw [h_out 0 (Or.inl le_rfl)]
      norm_num
  constructor
  · rw [heq]
    exact integral_poly
  · exact ⟨h_in, h_out⟩

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2⟩

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_3
