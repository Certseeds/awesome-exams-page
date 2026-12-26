module

public import awesome_exams.ma212.midterm.y2023_fall.p3_4.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_4

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

private lemma weight34_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p : Fin 2 × Fin 3) :
    0 ≤ weight34 α β p := by
  unfold weight34
  split_ifs <;> first | exact hα | exact hβ | norm_num

set_option linter.flexible false in
private lemma joint34_real_apply {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (s : Set (Fin 2 × Fin 3)) :
    (joint34 α β).real s =
      ∑ p : Fin 2 × Fin 3, if p ∈ s then weight34 α β p else 0 := by
  unfold joint34
  rw [measureReal_def]
  simp [smul_apply, Measure.dirac_apply]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hps : p ∈ s
    · simp [hps, ENNReal.toReal_ofReal (weight34_nonneg hα hβ p)]
    · simp [hps]
  · intro p _
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by by_cases h : p ∈ s <;> simp [h])).ne

private lemma joint34_real_cell {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (i : Fin 2) (j : Fin 3) :
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = i ∧ p.2 = j} =
      weight34 α β (i, j) := by
  rw [joint34_real_apply hα hβ]
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma joint34_real_row {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (i : Fin 2) :
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = i} =
      (if i = 0 then (3 / 50 + 3 / 20 + α) else (β + 7 / 20 + 21 / 100)) := by
  rw [joint34_real_apply hα hβ]
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight34]

private lemma joint34_real_col {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (j : Fin 3) :
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = j} =
      (if j = 0 then (3 / 50 + β) else if j = 1 then (3 / 20 + 7 / 20) else (α + 21 / 100)) := by
  rw [joint34_real_apply hα hβ]
  fin_cases j <;> simp [Fintype.sum_prod_type, weight34]

private lemma joint34_real_univ {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (joint34 α β).real Set.univ = 77 / 100 + α + β := by
  rw [joint34_real_apply hα hβ]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight34]
  ring

private lemma p34_1_aux {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsProbabilityMeasure (joint34 α β) ↔ α + β = 23 / 100 := by
  rw [isProbabilityMeasure_iff_real, joint34_real_univ hα hβ]
  constructor <;> intro h <;> linarith

private lemma p34_2_forward {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hind : indep34 α β) : α = 9 / 100 ∧ β = 7 / 50 := by
  rcases hind with ⟨hprob, hcell⟩
  have hsum : α + β = 23 / 100 := (p34_1_aux hα hβ).mp hprob
  have hrow0 : (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = 0} = 21 / 100 + α := by
    have h := joint34_real_row hα hβ 0
    simpa [show (3 : ℝ) / 50 + 3 / 20 = 21 / 100 by norm_num] using h
  have hcol2 : (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = 2} = α + 21 / 100 := by
    have h := joint34_real_col hα hβ 2
    simpa using h
  have hcell02 : (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = 0 ∧ p.2 = 2} = α := by
    have h := joint34_real_cell hα hβ 0 2
    simpa [weight34] using h
  have h02 := hcell 0 2
  rw [hcell02, hrow0, hcol2] at h02
  let t : ℝ := α + 21 / 100
  have ht : t = t ^ 2 + 21 / 100 := by
    dsimp [t]
    nlinarith [h02]
  have hfac : (10 * t - 7) * (10 * t - 3) = 0 := by nlinarith [ht]
  rcases mul_eq_zero.mp hfac with h | h
  · have hα49 : α = 49 / 100 := by dsimp [t] at h; linarith
    linarith
  · have hα9 : α = 9 / 100 := by dsimp [t] at h; linarith
    have hβ : β = 7 / 50 := by linarith
    exact ⟨hα9, hβ⟩

private lemma p34_2_backward {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α = 9 / 100 ∧ β = 7 / 50) : indep34 α β := by
  rcases hαβ with ⟨rfl, rfl⟩
  constructor
  · exact (p34_1_aux (by norm_num) (by norm_num)).mpr (by norm_num)
  · intro i j
    rw [joint34_real_cell (by norm_num : (0 : ℝ) ≤ 9 / 100) (by norm_num : (0 : ℝ) ≤ 7 / 50),
      joint34_real_row (by norm_num : (0 : ℝ) ≤ 9 / 100) (by norm_num : (0 : ℝ) ≤ 7 / 50),
      joint34_real_col (by norm_num : (0 : ℝ) ≤ 9 / 100) (by norm_num : (0 : ℝ) ≤ 7 / 50)]
    fin_cases i <;> fin_cases j <;>
      simp [weight34] <;> norm_num

theorem p3_4_1 : p3_4_1_stmt := by
  intro α β hα hβ
  exact p34_1_aux hα hβ

theorem p3_4_2 : p3_4_2_stmt := by
  intro α β hα hβ
  constructor
  · exact p34_2_forward hα hβ
  · exact p34_2_backward hα hβ

theorem p3_4_3 : p3_4_3_stmt := by
  intro α β hα hβ hind
  rcases p34_2_forward hα hβ hind with ⟨hα9, hβ7⟩
  subst α
  subst β
  have hrow0 : (joint34 (9 / 100) (7 / 50)).real {p : Fin 2 × Fin 3 | p.1 = 0} = 3 / 10 := by
    have h := joint34_real_row hα hβ 0
    simpa [show (3 : ℝ) / 50 + 3 / 20 + 9 / 100 = 3 / 10 by norm_num] using h
  have hrow1 : (joint34 (9 / 100) (7 / 50)).real {p : Fin 2 × Fin 3 | p.1 = 1} = 7 / 10 := by
    have h := joint34_real_row hα hβ 1
    simpa [show (7 : ℝ) / 50 + 7 / 20 + 21 / 100 = 7 / 10 by norm_num] using h
  have hcol0 : (joint34 (9 / 100) (7 / 50)).real {p : Fin 2 × Fin 3 | p.2 = 0} = 1 / 5 := by
    have h := joint34_real_col hα hβ 0
    simpa [show (3 : ℝ) / 50 + 7 / 50 = 1 / 5 by norm_num] using h
  have hcol1 : (joint34 (9 / 100) (7 / 50)).real {p : Fin 2 × Fin 3 | p.2 = 1} = 1 / 2 := by
    have h := joint34_real_col hα hβ 1
    simpa [show (3 : ℝ) / 20 + 7 / 20 = 1 / 2 by norm_num] using h
  have hcol2 : (joint34 (9 / 100) (7 / 50)).real {p : Fin 2 × Fin 3 | p.2 = 2} = 3 / 10 := by
    have h := joint34_real_col hα hβ 2
    simpa [show (9 : ℝ) / 100 + 21 / 100 = 3 / 10 by norm_num] using h
  exact ⟨hrow0, hrow1, hcol0, hcol1, hcol2⟩

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2, p3_4_3⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p3_4
