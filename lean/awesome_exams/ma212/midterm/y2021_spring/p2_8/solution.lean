module

public import awesome_exams.ma212.midterm.y2021_spring.p2_8.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_8

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma volume_real_prod_Icc (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Set.Icc (a : ℝ) b ×ˢ Set.Icc c d) = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]

private lemma volume_real_prod_Ioc (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Set.Ioc (a : ℝ) b ×ˢ Set.Ioc c d) = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hcd]

private lemma prob28 : IsProbabilityMeasure joint28 := by
  rw [isProbabilityMeasure_iff_real]
  unfold joint28
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hrestrict : ((volume : Measure (ℝ × ℝ)).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2)).real Set.univ =
      volume.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2) := by
    rw [measureReal_restrict_apply_univ]
  rw [hrestrict, volume_real_prod_Icc _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

private lemma joint28_real_set {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    joint28.real S = (1 / 2) * volume.real (S ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2)) := by
  unfold joint28
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [measureReal_restrict_apply hS]

theorem p2_8 : p2_8_stmt := by
  refine ⟨prob28, ?_⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ 1 / 2 ∨ p.2 ≤ 1 / 2}
  have hSmeas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (1 / 2 : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (1 / 2 : ℝ)} :=
      measurableSet_le measurable_snd measurable_const
    exact h1.union h2
  have hreal := joint28_real_set hSmeas
  change joint28.real S = 5 / 8
  rw [hreal]
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2
  let T : Set (ℝ × ℝ) := Set.Ioc (1 / 2 : ℝ) 1 ×ˢ Set.Ioc (1 / 2 : ℝ) 2
  have hTsub : T ⊆ R := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    exact ⟨⟨le_trans (by norm_num) (le_of_lt hp1.1), hp1.2⟩,
      ⟨le_trans (by norm_num) (le_of_lt hp2.1), hp2.2⟩⟩
  have hTmeas : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioc
  have hSinter : S ∩ R = R \ T := by
    ext p
    simp only [S, T, R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc,
      Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hS, hp1, hp2⟩
      refine ⟨⟨hp1, hp2⟩, ?_⟩
      rintro ⟨⟨h1a, _⟩, ⟨h2a, _⟩⟩
      rcases hS with h | h <;> linarith
    · rintro ⟨⟨hp1, hp2⟩, hT⟩
      refine ⟨?_, hp1, hp2⟩
      by_cases h1 : p.1 ≤ 1 / 2
      · exact Or.inl h1
      · right
        by_contra h2
        exact hT ⟨⟨lt_of_not_ge h1, hp1.2⟩, ⟨lt_of_not_ge h2, hp2.2⟩⟩
  rw [hSinter]
  have hvolR : volume.real R = 2 := by
    rw [volume_real_prod_Icc _ _ _ _ (by norm_num) (by norm_num)]
    norm_num
  have hvolT : volume.real T = 3 / 4 := by
    rw [volume_real_prod_Ioc _ _ _ _ (by norm_num) (by norm_num)]
    norm_num
  have hRne : volume R ≠ ∞ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  rw [measureReal_sdiff hTsub hTmeas hRne, hvolR, hvolT]
  norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p2_8
