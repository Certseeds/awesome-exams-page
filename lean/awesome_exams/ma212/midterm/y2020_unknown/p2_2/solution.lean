module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_2.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_2

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma unifFin4_22_univ : unifFin4_22 Set.univ = 1 := by
  unfold unifFin4_22
  rw [Measure.uniformOfFinset]
  rw [sum_apply]
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  simp only [Finset.sum_const, hcard]
  simp only [nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma unifFin4_22_prob : IsProbabilityMeasure unifFin4_22 := by
  rw [isProbabilityMeasure_iff]
  exact unifFin4_22_univ

private lemma unifFin4_22_finite : IsFiniteMeasure unifFin4_22 := by
  refine ⟨?_⟩
  rw [unifFin4_22_univ]
  exact ENNReal.one_lt_top

private lemma unifFin4_22_real_singleton (i : Fin 4) :
    unifFin4_22.real {i} = 1 / 4 := by
  unfold unifFin4_22
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
  have hmem : i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ i
  rw [ite_eq_left hmem]
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [hcard]
  norm_num

private lemma unifFin4_22_real_pair (i j : Fin 4) (hij : i ≠ j) :
    unifFin4_22.real ({i, j} : Set (Fin 4)) = 1 / 2 := by
  have := unifFin4_22_finite
  have hset : ({i, j} : Set (Fin 4)) = {i} ∪ {j} := by
    ext x
    simp [or_comm]
  have hdisj : Disjoint ({i} : Set (Fin 4)) {j} := by
    rw [Set.disjoint_left]
    intro x hx hy
    rw [Set.mem_singleton_iff] at hx hy
    exact hij (hx.symm.trans hy)
  rw [hset, measureReal_union hdisj (measurableSet_singleton j)]
  rw [unifFin4_22_real_singleton i, unifFin4_22_real_singleton j]
  norm_num

private lemma unifFin4_22_real_triple :
    unifFin4_22.real ({0, 1, 2} : Set (Fin 4)) = 3 / 4 := by
  have := unifFin4_22_finite
  have hset : ({0, 1, 2} : Set (Fin 4)) = ({0, 1} : Set (Fin 4)) ∪ {2} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hdisj : Disjoint ({0, 1} : Set (Fin 4)) {2} := by
    rw [Set.disjoint_left]
    intro x hx h2
    rw [Set.mem_singleton_iff] at h2
    subst h2
    simp at hx
  rw [hset, measureReal_union hdisj (measurableSet_singleton 2)]
  rw [unifFin4_22_real_pair 0 1 (by decide), unifFin4_22_real_singleton 2]
  norm_num

theorem p2_2 : p2_2_stmt := by
  constructor
  · intro Ω _ P _ A B C p h
    rcases h with ⟨hA, hB, hC, hpA, hpB, hpC, hpAB, hpAC, hpBC, hpABC⟩
    have hABm : MeasurableSet (A ∩ B) := hA.inter hB
    have hU : P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
      have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
      linarith
    have hUC : P.real ((A ∪ B) ∪ C) =
        P.real (A ∪ B) + P.real C - P.real ((A ∪ B) ∩ C) := by
      have h := measureReal_union_add_inter (μ := P) (s := A ∪ B) (t := C) hC
      linarith
    have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    have hBCm : MeasurableSet (B ∩ C) := hB.inter hC
    have hInterEq : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    have hUCinter : P.real ((A ∪ B) ∩ C) =
        P.real (A ∩ C) + P.real (B ∩ C) - P.real (A ∩ B ∩ C) := by
      rw [hdist]
      have h := measureReal_union_add_inter (μ := P) (s := A ∩ C) (t := B ∩ C) hBCm
      rw [hInterEq] at h
      linarith
    have hU3 : P.real (A ∪ B ∪ C) =
        P.real A + P.real B + P.real C - P.real (A ∩ B) - P.real (A ∩ C) -
          P.real (B ∩ C) + P.real (A ∩ B ∩ C) := by
      rw [hUC, hU, hUCinter]
      ring
    rw [hU3, hpA, hpB, hpC, hpAB, hpAC, hpBC, hpABC]
    nlinarith [sq_nonneg (p - 1 / 2)]
  · have hprob : IsProbabilityMeasure unifFin4_22 := unifFin4_22_prob
    have hsetA : eventA22 = ({0, 1} : Set (Fin 4)) := by
      ext i
      simp [eventA22]
    have hsetB : eventB22 = ({0, 2} : Set (Fin 4)) := by
      ext i
      simp [eventB22]
    have hsetC : eventC22 = ({1, 2} : Set (Fin 4)) := by
      ext i
      simp [eventC22]
    have hsetAB : eventA22 ∩ eventB22 = ({0} : Set (Fin 4)) := by
      ext i
      fin_cases i <;> simp [eventA22, eventB22]
    have hsetAC : eventA22 ∩ eventC22 = ({1} : Set (Fin 4)) := by
      ext i
      fin_cases i <;> simp [eventA22, eventC22]
    have hsetBC : eventB22 ∩ eventC22 = ({2} : Set (Fin 4)) := by
      ext i
      fin_cases i <;> simp [eventB22, eventC22]
    have hsetABC : eventA22 ∩ eventB22 ∩ eventC22 = (∅ : Set (Fin 4)) := by
      ext i
      fin_cases i <;> simp [eventA22, eventB22, eventC22]
    have hsetU : eventA22 ∪ eventB22 ∪ eventC22 = ({0, 1, 2} : Set (Fin 4)) := by
      ext i
      fin_cases i <;> simp [eventA22, eventB22, eventC22]
    have hA_val : unifFin4_22.real eventA22 = 1 / 2 := by
      rw [hsetA]
      exact unifFin4_22_real_pair 0 1 (by decide)
    have hB_val : unifFin4_22.real eventB22 = 1 / 2 := by
      rw [hsetB]
      exact unifFin4_22_real_pair 0 2 (by decide)
    have hC_val : unifFin4_22.real eventC22 = 1 / 2 := by
      rw [hsetC]
      exact unifFin4_22_real_pair 1 2 (by decide)
    have hAB_val : unifFin4_22.real (eventA22 ∩ eventB22) = 1 / 4 := by
      rw [hsetAB]
      exact unifFin4_22_real_singleton 0
    have hAC_val : unifFin4_22.real (eventA22 ∩ eventC22) = 1 / 4 := by
      rw [hsetAC]
      exact unifFin4_22_real_singleton 1
    have hBC_val : unifFin4_22.real (eventB22 ∩ eventC22) = 1 / 4 := by
      rw [hsetBC]
      exact unifFin4_22_real_singleton 2
    have hABC_val : unifFin4_22.real (eventA22 ∩ eventB22 ∩ eventC22) = 0 := by
      rw [hsetABC]
      simp
    have hunion_val : unifFin4_22.real (eventA22 ∪ eventB22 ∪ eventC22) = 3 / 4 := by
      rw [hsetU]
      exact unifFin4_22_real_triple
    refine ⟨hprob, ?_, hunion_val⟩
    refine ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete, MeasurableSet.of_discrete,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hA_val
    · simpa using hB_val
    · simpa using hC_val
    · rw [hAB_val]
      norm_num
    · rw [hAC_val]
      norm_num
    · rw [hBC_val]
      norm_num
    · exact hABC_val

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_2
