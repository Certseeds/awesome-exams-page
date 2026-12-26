module

public import awesome_exams.ma212.midterm.y2021_spring.p2_6.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_6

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

theorem p2_6 : p2_6_stmt := by
  constructor
  · unfold expMeasure26
    exact isProbabilityMeasure_expMeasure (by norm_num)
  · intro a ha
    unfold condProb26 expMeasure26
    have hset : Set.Ioc a (a + 1) ∩ Set.Ioi a = Set.Ioc a (a + 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h, _⟩
        exact h
      · intro h
        exact ⟨h, h.1⟩
    rw [hset]
    have hsub : Set.Ioi (a + 1) ⊆ Set.Ioi a := by
      intro x hx
      exact lt_trans (by linarith : a < a + 1) hx
    have hset2 : Set.Ioi a \ Set.Ioi (a + 1) = Set.Ioc a (a + 1) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_lt]
    have hIoc : (expMeasure 1).real (Set.Ioc a (a + 1)) =
        Real.exp (-a) - Real.exp (-(a + 1)) := by
      haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
      rw [← hset2, measureReal_sdiff hsub measurableSet_Ioi]
      rw [expMeasure_Ioi_real (by norm_num) (by linarith : (0 : ℝ) ≤ a),
        expMeasure_Ioi_real (by norm_num) (by linarith : (0 : ℝ) ≤ a + 1)]
      have h1 : -(1 * a) = -a := by ring
      have h2 : -(1 * (a + 1)) = -(a + 1) := by ring
      rw [h1, h2]
    have hden : (expMeasure 1).real (Set.Ioi a) = Real.exp (-a) := by
      rw [expMeasure_Ioi_real (by norm_num) (by linarith : (0 : ℝ) ≤ a)]
      norm_num
    rw [hIoc, hden]
    have hne : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
    have hexp : Real.exp (-(a + 1)) = Real.exp (-a) * Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [hne]

end

end awesome_exams.ma212.midterm.y2021_spring.p2_6
