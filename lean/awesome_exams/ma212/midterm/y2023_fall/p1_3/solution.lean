module

public import awesome_exams.ma212.midterm.y2023_fall.p1_3.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_3

open MeasureTheory

@[expose] public section

private lemma exp1_real_Iic (x : ℝ) (hx : 0 ≤ x) :
    exp1Measure13.real (Set.Iic x) = 1 - Real.exp (-x) := by
  unfold exp1Measure13
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  rw [← ProbabilityTheory.cdf_eq_real]
  rw [ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
  simp [hx]

theorem p1_3 : p1_3_stmt := by
  haveI hprob : IsProbabilityMeasure exp1Measure13 := by
    unfold exp1Measure13
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  constructor
  · exact hprob
  · intro a ha
    unfold condProb13
    have hAB : Set.Iic (a + 1) ∩ Set.Ioi a = Set.Ioc a (a + 1) := by
      rw [Set.inter_comm, Set.Ioi_inter_Iic]
    have hunion : Set.Iic (a + 1) = Set.Iic a ∪ Set.Ioc a (a + 1) :=
      (Set.Iic_union_Ioc_eq_Iic (by linarith : a ≤ a + 1)).symm
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a (a + 1)) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact not_lt_of_ge h1 h2.1
    have hIoc : exp1Measure13.real (Set.Ioc a (a + 1)) =
        exp1Measure13.real (Set.Iic (a + 1)) - exp1Measure13.real (Set.Iic a) := by
      have h := measureReal_union (μ := exp1Measure13) hdisj
        (measurableSet_Ioc (a := a) (b := a + 1))
      rw [← hunion] at h
      linarith
    have hIoi : exp1Measure13.real (Set.Ioi a) =
        1 - exp1Measure13.real (Set.Iic a) := by
      have h := measureReal_compl (μ := exp1Measure13) (s := Set.Iic a) measurableSet_Iic
      have hcompl : (Set.Iic a)ᶜ = Set.Ioi a := by
        ext x; simp
      rw [hcompl, probReal_univ] at h
      linarith
    rw [hAB, hIoi, hIoc]
    rw [exp1_real_Iic (a + 1) (by linarith), exp1_real_Iic a ha.le]
    have hpos : 0 < Real.exp (-a) := Real.exp_pos _
    have hexp : Real.exp (-(a + 1)) = Real.exp (-a) * Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [hpos.ne']
    ring

end

end awesome_exams.ma212.midterm.y2023_fall.p1_3
