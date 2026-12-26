module

public import awesome_exams.ma102a.midterm.y2023_spring.p3.statement
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring.p3

open MeasureTheory

public section

theorem p3_1 : p3_1_stmt := by
  intro f a b hab hfi hnonneg
  obtain ⟨hint, M, hM⟩ := hfi
  have hbound : ∀ x ∈ Set.Icc a b, |Real.sqrt (f x)| ≤ Real.sqrt M := by
    intro x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) (hM x hx))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr ?_,
    Real.sqrt M, hbound⟩
  apply Integrable.mono' (integrable_const (Real.sqrt M))
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  · apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hbound x ⟨hx.1.le, hx.2⟩

theorem p3_2 : p3_2_stmt := by
  refine ⟨counterexampleFun, 0, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp [counterexampleFun]
    · have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
      simp only [counterexampleFun, ite_eq_right hx0, ite_eq_left hxI]
      exact hxI.1
  · refine ⟨?_, 1, ?_⟩
    · have heq : Set.EqOn (fun x => x) counterexampleFun (Set.uIoc (0 : ℝ) 1) := by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hx0 : x ≠ 0 := ne_of_gt hx.1
        have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2⟩
        simp only [counterexampleFun, ite_eq_right hx0, ite_eq_left hxI]
      exact IntervalIntegrable.congr heq intervalIntegral.intervalIntegrable_id
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        norm_num [counterexampleFun]
      · have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
        simp only [counterexampleFun, ite_eq_right hx0, ite_eq_left hxI, abs_of_nonneg hx.1]
        exact hx.2
  · intro hR
    obtain ⟨_, M, hM⟩ := hR
    set B : ℝ := max M 1 + 1 with hB_def
    have hMle : M ≤ max M 1 := le_max_left _ _
    have hB1 : 1 ≤ B := by
      have h1 : 1 ≤ max M 1 := le_max_right _ _
      linarith
    have hB0 : 0 < B := by linarith
    have hx0_pos : 0 < (1 / B) ^ 2 := by positivity
    have hinv : 1 / B ≤ 1 := (div_le_one hB0).mpr hB1
    have hx0_le : (1 / B) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hx0_mem : (1 / B) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0_pos.le, hx0_le⟩
    have hval := hM _ hx0_mem
    dsimp only at hval
    have hce : counterexampleFun ((1 / B) ^ 2) = (1 / B) ^ 2 := by
      have hne : (1 / B) ^ 2 ≠ 0 := ne_of_gt hx0_pos
      have hmem : (1 / B) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0_pos, hx0_le⟩
      simp only [counterexampleFun, ite_eq_right hne, ite_eq_left hmem]
    rw [hce, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / B)] at hval
    have hB : 1 / (1 / B) = B := by
      field_simp
    rw [hB, abs_of_pos hB0] at hval
    linarith

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p3
