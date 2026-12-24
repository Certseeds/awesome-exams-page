module

public import awesome_exams.ma212.final.y2022_spring.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_3

open MeasureTheory ProbabilityTheory

public section

private lemma measurable_pdf23 : Measurable pdf23 := by
  unfold pdf23
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma law23_real_apply (s : Set ℝ) (hs : MeasurableSet s) :
    law23.real s = ∫ x in s, pdf23 x := by
  unfold law23
  rw [withDensity_real_apply_eq_integral (μ := (volume : Measure ℝ))
    (f := fun x : ℝ => ENNReal.ofReal (pdf23 x))]
  · refine setIntegral_congr_fun hs fun x _ => ?_
    rw [ENNReal.toReal_ofReal]
    unfold pdf23
    split_ifs <;> positivity
  · exact (Measurable.ennreal_ofReal measurable_pdf23).aemeasurable.restrict
  · filter_upwards with x _
    exact ENNReal.ofReal_lt_top
  · exact hs.nullMeasurableSet

private lemma integral_pdf23_Icc :
    ∫ x in Set.Icc (1 : ℝ) 2, pdf23 x = Real.exp (-1) - Real.exp (-2) := by
  have hcongr : ∫ x in Set.Icc (1 : ℝ) 2, pdf23 x
      = ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hx0 : 0 < x := by linarith [hx.1]
    simp [pdf23, hx0]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_comp_neg (f := Real.exp)]
  rw [integral_exp]

private lemma integral_pdf23_Ici :
    ∫ x in Set.Ici (1 : ℝ), pdf23 x = Real.exp (-1) := by
  have hcongr : ∫ x in Set.Ici (1 : ℝ), pdf23 x
      = ∫ x in Set.Ici (1 : ℝ), Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    have hx' : (1 : ℝ) ≤ x := hx
    have hx0 : 0 < x := by linarith
    simp [pdf23, hx0]
  rw [hcongr, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

set_option linter.flexible false in
theorem p2_3 : p2_3_stmt := by
  intro Ω _ P _ X hX
  dsimp only [condProb]
  have hset : {ω : Ω | X ω ≤ 2} ∩ {ω : Ω | 1 ≤ X ω}
      = (fun ω => X ω) ⁻¹' Set.Icc (1 : ℝ) 2 := by
    ext ω
    simp [Set.mem_Icc]
    constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  have hsetB : {ω : Ω | 1 ≤ X ω} = (fun ω => X ω) ⁻¹' Set.Ici (1 : ℝ) := rfl
  rw [hset, hsetB]
  change P.real {ω : Ω | 1 ≤ X ω ∧ X ω ≤ 2} /
      P.real {ω : Ω | 1 ≤ X ω} = 1 - Real.exp (-1)
  rw [hX.measureReal_eq (p := fun x : ℝ => 1 ≤ x ∧ x ≤ 2) measurableSet_Icc]
  rw [hX.measureReal_eq (p := fun x : ℝ => 1 ≤ x) measurableSet_Ici]
  change law23.real (Set.Icc (1 : ℝ) 2) / law23.real (Set.Ici (1 : ℝ)) = 1 - Real.exp (-1)
  rw [law23_real_apply _ measurableSet_Icc, law23_real_apply _ measurableSet_Ici,
    integral_pdf23_Icc, integral_pdf23_Ici]
  have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp2]
  field_simp [Real.exp_ne_zero]

end

end awesome_exams.ma212.final.y2022_spring.p2_3
