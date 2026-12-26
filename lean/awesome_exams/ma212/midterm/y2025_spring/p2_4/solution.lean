module

public import awesome_exams.ma212.midterm.y2025_spring.p2_4.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Separation.CompletelyRegular
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_4

open MeasureTheory

@[expose] public section

private lemma expMeasure_Ici_real {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure lam).real (Set.Ici t) =
      Real.exp (-(lam * t)) := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  haveI : NullSingletonClass (ProbabilityTheory.expMeasure lam) := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    infer_instance
  have hIic : (ProbabilityTheory.expMeasure lam).real (Set.Iic t) =
      1 - Real.exp (-(lam * t)) := by
    have h := ProbabilityTheory.cdf_expMeasure_eq hlam t
    rw [ProbabilityTheory.cdf_eq_real] at h
    rw [h, ite_eq_left ht]
  have hIio : (ProbabilityTheory.expMeasure lam).real (Set.Iio t) =
      (ProbabilityTheory.expMeasure lam).real (Set.Iic t) := by
    have hset : Set.Iic t = Set.Iio t ∪ ({t} : Set ℝ) := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hy
        by_cases h : y = t
        · exact Or.inr h
        · exact Or.inl (lt_of_le_of_ne hy h)
      · rintro (h | h)
        · exact le_of_lt h
        · exact le_of_eq h
    have hdisj : Disjoint (Set.Iio t) ({t} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro y hy hmem
      rw [Set.mem_singleton_iff] at hmem
      rw [hmem] at hy
      exact (lt_irrefl t) hy
    rw [hset, measureReal_union hdisj (measurableSet_singleton t)]
    simp [Measure.real]
  have hcompl : (ProbabilityTheory.expMeasure lam).real (Set.Ici t) =
      1 - (ProbabilityTheory.expMeasure lam).real (Set.Iio t) := by
    have h := measureReal_add_measureReal_compl (μ := ProbabilityTheory.expMeasure lam)
      (s := Set.Iio t) measurableSet_Iio
    have hset : (Set.Iio t)ᶜ = Set.Ici t := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_Ici, not_lt]
    rw [hset, probReal_univ] at h
    linarith
  rw [hcompl, hIio, hIic]
  ring

private lemma expMeasure_real_Ioi_eq_Ici {lam t : ℝ} (hlam : 0 < lam) :
    (ProbabilityTheory.expMeasure lam).real (Set.Ioi t) =
      (ProbabilityTheory.expMeasure lam).real (Set.Ici t) := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  haveI : NullSingletonClass (ProbabilityTheory.expMeasure lam) := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    infer_instance
  have hset : Set.Ici t = Set.Ioi t ∪ ({t} : Set ℝ) := by
    ext y
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_cases h : y = t
      · exact Or.inr h
      · exact Or.inl (lt_of_le_of_ne hy (Ne.symm h))
    · rintro (h | h)
      · exact le_of_lt h
      · exact le_of_eq h.symm
  have hdisj : Disjoint (Set.Ioi t) ({t} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hy
    exact (lt_irrefl t) hy
  rw [hset, measureReal_union hdisj (measurableSet_singleton t)]
  simp [Measure.real]

theorem p2_4 : p2_4_stmt := by
  refine ⟨?_, ?_⟩
  · unfold expMeasure24
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  · intro a ha
    unfold condProb24 expMeasure24
    have hset : Set.Ici (a + 1) ∩ Set.Ioi a = Set.Ici (a + 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro ⟨h, _⟩
        exact h
      · intro h
        exact ⟨h, by linarith⟩
    rw [hset]
    have hIci : (ProbabilityTheory.expMeasure 1).real (Set.Ici (a + 1)) =
        Real.exp (-(a + 1)) := by
      have h := expMeasure_Ici_real (lam := 1) (t := a + 1) (by norm_num) (by linarith)
      rw [show -(1 * (a + 1)) = -(a + 1) by ring] at h
      exact h
    have hIoi : (ProbabilityTheory.expMeasure 1).real (Set.Ioi a) =
        Real.exp (-a) := by
      rw [expMeasure_real_Ioi_eq_Ici (lam := 1) (by norm_num)]
      have h := expMeasure_Ici_real (lam := 1) (t := a) (by norm_num) (by linarith : 0 ≤ a)
      rw [show -(1 * a) = -a by ring] at h
      exact h
    rw [hIci, hIoi]
    have hne : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
    have hexp : Real.exp (-(a + 1)) = Real.exp (-a) * Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [hne]

end

end awesome_exams.ma212.midterm.y2025_spring.p2_4
