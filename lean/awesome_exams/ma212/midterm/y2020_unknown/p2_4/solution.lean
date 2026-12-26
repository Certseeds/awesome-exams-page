module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_4.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_4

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

theorem p2_4 : p2_4_stmt := by
  intro lam hlam
  haveI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  haveI hmin : IsProbabilityMeasure (minLaw24 lam) := by
    unfold minLaw24 expPair24
    infer_instance
  constructor
  · exact hmin
  · intro t ht
    have hmap : (minLaw24 lam).real (Set.Ici t) =
        (expPair24 lam).real ((fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Set.Ici t) := by
      unfold minLaw24
      rw [map_measureReal_apply (measurable_fst.min measurable_snd) measurableSet_Ici]
    have hpre : (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Set.Ici t =
        Set.Ici t ×ˢ Set.Ici t := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_prod]
      constructor
      · intro h
        exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩
      · rintro ⟨h1, h2⟩
        exact le_min h1 h2
    rw [hmap, hpre]
    unfold expPair24
    rw [measureReal_prod_prod]
    rw [expMeasure_Ici_real hlam ht]
    rw [← Real.exp_add]
    congr 1
    ring

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_4
