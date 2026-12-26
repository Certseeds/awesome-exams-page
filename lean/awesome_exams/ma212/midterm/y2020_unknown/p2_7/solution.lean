module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_7.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_7

open MeasureTheory ProbabilityTheory

@[expose] public section

private lemma expMeasure_Ici_real {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (expMeasure lam).real (Set.Ici t) = Real.exp (-(lam * t)) := by
  haveI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  haveI : NullSingletonClass (expMeasure lam) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have hIic : (expMeasure lam).real (Set.Iic t) = 1 - Real.exp (-(lam * t)) := by
    have h := cdf_expMeasure_eq hlam t
    rw [cdf_eq_real] at h
    rw [h, ite_eq_left ht]
  have hIio : (expMeasure lam).real (Set.Iio t) = (expMeasure lam).real (Set.Iic t) := by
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
  have hcompl : (expMeasure lam).real (Set.Ici t) =
      1 - (expMeasure lam).real (Set.Iio t) := by
    have h := measureReal_add_measureReal_compl (μ := expMeasure lam)
      (s := Set.Iio t) measurableSet_Iio
    have hset : (Set.Iio t)ᶜ = Set.Ici t := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_Ici, not_lt]
    rw [hset, probReal_univ] at h
    linarith
  rw [hcompl, hIio, hIic]
  ring

private lemma expMeasure_real_Ioi_eq_Ici {lam t : ℝ} (hlam : 0 < lam) :
    (expMeasure lam).real (Set.Ioi t) = (expMeasure lam).real (Set.Ici t) := by
  haveI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  haveI : NullSingletonClass (expMeasure lam) := by
    unfold expMeasure gammaMeasure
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

private lemma expMeasure_Ioi_real {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (expMeasure lam).real (Set.Ioi t) = Real.exp (-(lam * t)) := by
  rw [expMeasure_real_Ioi_eq_Ici hlam, expMeasure_Ici_real hlam ht]

theorem p2_7 : p2_7_stmt := by
  haveI hprob : IsProbabilityMeasure exp1Measure27 := by
    unfold exp1Measure27
    exact isProbabilityMeasure_expMeasure (by norm_num)
  haveI hprob1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  constructor
  · exact hprob
  · unfold condProb27
    change (expMeasure 1).real (Set.Iic (2 : ℝ) ∩ Set.Ici (1 : ℝ)) /
        (expMeasure 1).real (Set.Ici (1 : ℝ)) = 1 - Real.exp (-1)
    have hset : Set.Iic (2 : ℝ) ∩ Set.Ici (1 : ℝ) = Set.Icc (1 : ℝ) 2 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
    have hIcc : (expMeasure 1).real (Set.Icc (1 : ℝ) 2) =
        Real.exp (-1) - Real.exp (-2) := by
      have hIcc_set : Set.Icc (1 : ℝ) 2 = Set.Ici (1 : ℝ) \ Set.Ioi (2 : ℝ) := by
        ext x
        simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, not_lt]
      rw [hIcc_set]
      have hsub : Set.Ioi (2 : ℝ) ⊆ Set.Ici (1 : ℝ) := by
        intro x hx
        simp only [Set.mem_Ioi] at hx
        simp only [Set.mem_Ici]
        linarith
      rw [measureReal_sdiff hsub measurableSet_Ioi]
      rw [expMeasure_Ici_real (by norm_num) (by norm_num : (0 : ℝ) ≤ 1),
        expMeasure_Ioi_real (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hden : (expMeasure 1).real (Set.Ici (1 : ℝ)) = Real.exp (-1) := by
      rw [expMeasure_Ici_real (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    rw [hset, hIcc, hden]
    have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp2]
    have hne : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_7
