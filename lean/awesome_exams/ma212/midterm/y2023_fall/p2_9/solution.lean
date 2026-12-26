module

public import awesome_exams.ma212.midterm.y2023_fall.p2_9.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_9

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma oneD29_isProbability (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    IsProbabilityMeasure (oneD29 p0) := by
  constructor
  unfold oneD29
  rw [Fin.sum_univ_two]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
  norm_num

private lemma oneD29_real_singleton (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) (i : Fin 2) :
    (oneD29 p0).real {i} = if i = 0 then p0 else 1 - p0 := by
  unfold oneD29
  rw [measureReal_def]
  fin_cases i <;> simp [Fin.sum_univ_two, h0, sub_nonneg.mpr h1]

private lemma cell_real (p0 q0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) (i j : Fin 2) :
    (independentModel29 p0 q0).real (cell29 i j) =
      (if i = 0 then p0 else 1 - p0) * (if j = 0 then q0 else 1 - q0) := by
  unfold independentModel29 cell29
  have hset : {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = j} = {i} ×ˢ {j} := by
    ext p
    simp [Prod.ext_iff]
  rw [hset, measureReal_prod_prod, oneD29_real_singleton p0 hp0 hp1 i,
    oneD29_real_singleton q0 hq0 hq1 j]

theorem p2_9 : p2_9_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ A B hA hB hInd hABc hAcB
    unfold binaryIndep29 at hInd
    rcases hInd with ⟨hAB, hABcInd, hAcBInd, _⟩
    let p := P.real A
    let q := P.real B
    let t := P.real (A ∩ B)
    have hp : p = P.real A := rfl
    have hq : q = P.real B := rfl
    have ht : t = P.real (A ∩ B) := rfl
    have hAcompl : P.real Aᶜ = 1 - p := by
      have h := measureReal_compl (μ := P) (s := A) hA
      rw [probReal_univ] at h
      rw [← hp] at h
      exact h
    have hBcompl : P.real Bᶜ = 1 - q := by
      have h := measureReal_compl (μ := P) (s := B) hB
      rw [probReal_univ] at h
      rw [← hq] at h
      exact h
    have hABval : t = p * q := by
      rw [ht, hAB, ← hp, ← hq]
    have hABcVal : p * (1 - q) = 1 / 4 := by
      have h := hABcInd
      rw [hBcompl, ← hp] at h
      linarith [h, hABc]
    have hAcBVal : (1 - p) * q = 1 / 6 := by
      have h := hAcBInd
      rw [hAcompl, ← hq] at h
      linarith [h, hAcB]
    have hp_sub : p - t = 1 / 4 := by
      nlinarith [hABcVal, hABval]
    have hq_sub : q - t = 1 / 6 := by
      nlinarith [hAcBVal, hABval]
    have hp_eq : p = t + 1 / 4 := by linarith
    have hq_eq : q = t + 1 / 6 := by linarith
    have ht2 : t = (t + 1 / 4) * (t + 1 / 6) := by
      have h := hABval
      rw [hp_eq, hq_eq] at h
      exact h
    have hfac : (2 * t - 1) * (12 * t - 1) = 0 := by nlinarith [ht2]
    change t = 1 / 2 ∨ t = 1 / 12
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  · haveI : IsProbabilityMeasure (oneD29 (3 / 4)) :=
      oneD29_isProbability (3 / 4) (by norm_num) (by norm_num)
    haveI : IsProbabilityMeasure (oneD29 (2 / 3)) :=
      oneD29_isProbability (2 / 3) (by norm_num) (by norm_num)
    unfold independentModel29
    infer_instance
  · rw [cell_real (3 / 4) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [cell_real (3 / 4) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [cell_real (3 / 4) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · haveI : IsProbabilityMeasure (oneD29 (1 / 3)) :=
      oneD29_isProbability (1 / 3) (by norm_num) (by norm_num)
    haveI : IsProbabilityMeasure (oneD29 (1 / 4)) :=
      oneD29_isProbability (1 / 4) (by norm_num) (by norm_num)
    unfold independentModel29
    infer_instance
  · rw [cell_real (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [cell_real (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [cell_real (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end

end awesome_exams.ma212.midterm.y2023_fall.p2_9
