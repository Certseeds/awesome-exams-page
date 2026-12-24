module

public import awesome_exams.ma212.final.y2023_spring.p2_6.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_6

open MeasureTheory
open scoped ENNReal

public section

private lemma squareMeasure26_prob : IsProbabilityMeasure squareMeasure26 := by
  constructor
  rw [squareMeasure26, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
  simp only [sub_zero]
  rw [smul_eq_mul]
  have hinner : ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal 2 = ENNReal.ofReal (4 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hinner]
  have houter : ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (4 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [houter]

private lemma cdfZ26_one : cdfZ26 1 = 1 / 4 := by
  rw [cdfZ26, measureReal_def, squareMeasure26, smul_apply,
    Measure.restrict_apply' (MeasurableSet.prod measurableSet_Icc measurableSet_Icc)]
  have hset : {p : ℝ × ℝ | zVal26 p ≤ 1} ∩
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, zVal26, Set.mem_prod, Set.mem_Icc,
      max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hp1, _⟩, ⟨hp2, _⟩⟩
      exact ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
    · rintro ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨hp1, by linarith⟩, ⟨hp2, by linarith⟩⟩
  rw [hset, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  rw [smul_eq_mul, mul_one]
  exact ENNReal.toReal_ofReal (by norm_num)

theorem p2_6 : p2_6_stmt := ⟨squareMeasure26_prob, cdfZ26_one⟩

end

end awesome_exams.ma212.final.y2023_spring.p2_6
