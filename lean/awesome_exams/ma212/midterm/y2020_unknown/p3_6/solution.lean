module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_6.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_6

open MeasureTheory
open scoped ENNReal

@[expose] public section

theorem p3_6_1 : p3_6_1_stmt := by
  intro x y
  unfold jointPDF36 fX36 condPDF36
  by_cases hx : 0 < x ∧ x < 1
  · rw [ite_eq_left hx]
    by_cases hy : 0 < y ∧ y < x
    · rw [ite_eq_left hy]
      have hcond : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < x :=
        ⟨hx.1, hx.2, hy.1, hy.2⟩
      rw [ite_eq_left hcond]
      simp
    · have hcond : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
        rintro ⟨_, _, h0, h1⟩
        exact hy ⟨h0, h1⟩
      rw [ite_eq_right hy, ite_eq_right hcond]
      simp
  · have hcond : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
      rintro ⟨h0, h1, _, _⟩
      exact hx ⟨h0, h1⟩
    rw [ite_eq_right hx, ite_eq_right hcond]
    simp

private lemma integral_fixed_y36 (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    (∫ x : ℝ, jointPDF36 x y ∂volume) = Real.log (1 / y) := by
  have hfun : (fun x : ℝ => jointPDF36 x y) =
      (Set.Ioo y 1).indicator (fun x : ℝ => 1 / x) := by
    funext x
    rw [p3_6_1 x y]
    by_cases hx : x ∈ Set.Ioo y 1
    · have hcond : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < x :=
        ⟨lt_trans hy0 hx.1, hx.2, hy0, hx.1⟩
      rw [ite_eq_left hcond, Set.indicator_of_mem hx]
    · have hcond : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
        rintro ⟨_, hx1, _, hyx⟩
        exact hx ⟨hyx, hx1⟩
      rw [ite_eq_right hcond, Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ioo]
  have hconv : (∫ x in Set.Ioo y 1, 1 / x) = ∫ x in y..1, 1 / x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy1.le]
  rw [hconv]
  rw [integral_one_div_of_pos hy0 (by norm_num : (0 : ℝ) < 1)]

private lemma jointPDF36_out_y (y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) (x : ℝ) :
    jointPDF36 x y = 0 := by
  rw [p3_6_1 x y]
  have hcond : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < x) := by
    rintro ⟨_, _, hy0, hyx⟩
    rcases hy with h | h <;> linarith
  rw [ite_eq_right hcond]

private lemma marginalY36_formula (y : ℝ) :
    marginalY36 y = if 0 < y ∧ y < 1 then Real.log (1 / y) else 0 := by
  unfold marginalY36
  by_cases hy : 0 < y ∧ y < 1
  · rw [integral_fixed_y36 y hy.1 hy.2]
    simp [hy]
  · have hzero : (fun x : ℝ => jointPDF36 x y) = fun _ => (0 : ℝ) := by
      funext x
      apply jointPDF36_out_y y _ x
      rcases not_and_or.mp hy with h | h
      · exact Or.inl (not_lt.mp h)
      · exact Or.inr (not_lt.mp h)
    rw [hzero]
    simp [hy]

theorem p3_6_2 : p3_6_2_stmt := by
  intro y
  exact marginalY36_formula y

private lemma jointPDF36_nonneg (x y : ℝ) : 0 ≤ jointPDF36 x y := by
  rw [p3_6_1 x y]
  split_ifs with hc
  · exact div_nonneg zero_le_one (le_of_lt (hc.1))
  · rfl

private lemma jointPDF36_meas : Measurable (fun p : ℝ × ℝ => jointPDF36 p.1 p.2) := by
  have hcond : MeasurableSet
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1} := by measurability
  rw [show (fun p : ℝ × ℝ => jointPDF36 p.1 p.2) =
      fun p : ℝ × ℝ => if p ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1}
        then 1 / p.1 else 0 from by
    funext p
    rw [p3_6_1 p.1 p.2]
    rfl]
  exact Measurable.ite hcond (by fun_prop) measurable_const

theorem p3_6_3 : p3_6_3_stmt := by
  unfold p3_6_3_stmt jointMeasure36
  have hmeasS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  rw [withDensity_real_apply _ hmeasS]
  have hzero : ∀ p ∈ {p : ℝ × ℝ | p.1 ≤ p.2}, jointPDF36 p.1 p.2 = 0 := by
    intro p hp
    rw [p3_6_1 p.1 p.2]
    have hcond : ¬ (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1) := by
      rintro ⟨_, _, _, hlt⟩
      exact not_lt_of_ge hp hlt
    rw [ite_eq_right hcond]
  have hcongr : (∫⁻ p in {p : ℝ × ℝ | p.1 ≤ p.2},
      ENNReal.ofReal (jointPDF36 p.1 p.2) ∂volume) = 0 := by
    rw [setLIntegral_congr_fun hmeasS (fun p hp => by rw [hzero p hp])]
    simp
  rw [hcongr]
  simp

theorem p3_6 : p3_6_stmt := ⟨p3_6_1, p3_6_2, p3_6_3⟩

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_6
