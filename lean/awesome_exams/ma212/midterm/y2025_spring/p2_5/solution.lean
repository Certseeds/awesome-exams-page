module

public import awesome_exams.ma212.midterm.y2025_spring.p2_5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_5

open MeasureTheory

@[expose] public section

private lemma uniform02_prob : IsProbabilityMeasure uniform02_25 := by
  rw [isProbabilityMeasure_iff_real]
  unfold uniform02_25
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num)]
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

private lemma exp1_prob : IsProbabilityMeasure exp1_25 := by
  unfold exp1_25
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)

private lemma uniform02_Iic_one : uniform02_25.real (Set.Iic (1 : ℝ)) = 1 / 2 := by
  unfold uniform02_25
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num)]
  rw [measureReal_restrict_apply measurableSet_Iic]
  have hset : Set.Iic (1 : ℝ) ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h0, _⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h1, h0, by linarith⟩
  rw [hset, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

private lemma exp1_Iic_one : exp1_25.real (Set.Iic (1 : ℝ)) = 1 - Real.exp (-1) := by
  unfold exp1_25
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have h := ProbabilityTheory.cdf_expMeasure_eq (r := 1) (by norm_num) (x := 1)
  rw [ProbabilityTheory.cdf_eq_real] at h
  rw [h]
  norm_num

private lemma mixture_prob : IsProbabilityMeasure mixture25 := by
  haveI hu := uniform02_prob
  haveI he := exp1_prob
  constructor
  unfold mixture25
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem p2_5 : p2_5_stmt := by
  haveI hu := uniform02_prob
  haveI he := exp1_prob
  haveI hm := mixture_prob
  refine ⟨hu, he, hm, ?_⟩
  unfold mixture25
  have hf1 : (ENNReal.ofReal ((3 : ℝ) / 5) • uniform02_25) (Set.Iic (1 : ℝ)) ≠ ⊤ := by
    rw [smul_apply]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hf2 : (ENNReal.ofReal ((2 : ℝ) / 5) • exp1_25) (Set.Iic (1 : ℝ)) ≠ ⊤ := by
    rw [smul_apply]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  rw [measureReal_add_apply hf1 hf2]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  rw [uniform02_Iic_one, exp1_Iic_one]
  ring

end

end awesome_exams.ma212.midterm.y2025_spring.p2_5
