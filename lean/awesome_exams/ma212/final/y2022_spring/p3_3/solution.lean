module

public import awesome_exams.ma212.final.y2022_spring.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_3

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

private lemma integral_exp_neg_mul_Ioi (c : ℝ) (hc : 0 < c) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-(c * x)) = 1 / c := by
  have hc' : -c < 0 := by linarith
  have := integral_exp_mul_Ioi (a := -c) hc' 0
  have hrew : (fun x : ℝ => Real.exp (-(c * x))) = fun x : ℝ => Real.exp ((-c) * x) := by
    ext x; ring_nf
  rw [hrew, this]
  simp

private lemma integrable_exp_neg_mul_Ioi (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Set.Ioi 0) := by
  have hc' : -c < 0 := by linarith
  have h := integrableOn_exp_mul_Ioi (a := -c) hc' 0
  refine h.congr_fun_ae ?_
  filter_upwards with x
  congr 1
  ring

private lemma lintegral_exp_neg_mul_Ioi (c : ℝ) (hc : 0 < c) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * x)))
      = ENNReal.ofReal (1 / c) := by
  have hint := integrable_exp_neg_mul_Ioi c hc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ => Real.exp (-(c * x)) :=
    ae_of_all _ fun x => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ => Real.exp (-(c * x))) hint hnn
  rw [← h, integral_exp_neg_mul_Ioi c hc]

private lemma measurable_ind_quad (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator f) :=
  hf.indicator measurableSet_Ioi

private lemma marginalX_6 (x : ℝ) :
    marginalXPDF33 6 x = if 0 < x then 3 * Real.exp (-(3 * x)) else 0 := by
  unfold marginalXPDF33
  by_cases hx : 0 < x
  · rw [if_pos hx]
    have hfun : (fun y : ℝ => jointPDF33 6 x y)
        = (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => 6 * Real.exp (-(3 * x)) * Real.exp (-(2 * y))) := by
      ext y
      by_cases hy : 0 < y
      · have hcond : 0 < x ∧ 0 < y := ⟨hx, hy⟩
        rw [jointPDF33, if_pos hcond, Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
        have hexp : Real.exp (-(3 * x) - 2 * y)
            = Real.exp (-(3 * x)) * Real.exp (-(2 * y)) := by
          rw [show -(3 * x) - 2 * y = -(3 * x) + -(2 * y) by ring, Real.exp_add]
        rw [hexp]
        ring
      · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hy h.2
        rw [jointPDF33, if_neg hcond,
          Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from fun h => hy h)]
    rw [hfun, integral_indicator measurableSet_Ioi]
    rw [integral_const_mul]
    have h2 : ∫ y : ℝ in Set.Ioi 0, Real.exp (-(2 * y)) = 1 / 2 := by
      simpa using integral_exp_neg_mul_Ioi 2 (by norm_num)
    rw [h2]
    ring
  · rw [if_neg hx]
    have hzero : ∀ y : ℝ, jointPDF33 6 x y = 0 := by
      intro y
      have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
      simp [jointPDF33, hcond]
    simp [hzero]

private lemma marginalY_6 (y : ℝ) :
    marginalYPDF33 6 y = if 0 < y then 2 * Real.exp (-(2 * y)) else 0 := by
  unfold marginalYPDF33
  by_cases hy : 0 < y
  · rw [if_pos hy]
    have hfun : (fun x : ℝ => jointPDF33 6 x y)
        = (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => 6 * Real.exp (-(2 * y)) * Real.exp (-(3 * x))) := by
      ext x
      by_cases hx : 0 < x
      · have hcond : 0 < x ∧ 0 < y := ⟨hx, hy⟩
        rw [jointPDF33, if_pos hcond, Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
        have hexp : Real.exp (-(3 * x) - 2 * y)
            = Real.exp (-(2 * y)) * Real.exp (-(3 * x)) := by
          rw [show -(3 * x) - 2 * y = -(2 * y) + -(3 * x) by ring, Real.exp_add]
        rw [hexp]
        ring
      · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
        rw [jointPDF33, if_neg hcond,
          Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from fun h => hx h)]
    rw [hfun, integral_indicator measurableSet_Ioi]
    rw [integral_const_mul]
    have h3 : ∫ x : ℝ in Set.Ioi 0, Real.exp (-(3 * x)) = 1 / 3 := by
      simpa using integral_exp_neg_mul_Ioi 3 (by norm_num)
    rw [h3]
    ring
  · rw [if_neg hy]
    have hzero : ∀ x : ℝ, jointPDF33 6 x y = 0 := by
      intro x
      have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hy h.2
      simp [jointPDF33, hcond]
    simp [hzero]


private lemma lintegral_joint_eq (b : ℝ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (jointPDF33 b p.1 p.2) ∂volume
      = ENNReal.ofReal (b / 6) := by
  by_cases hb : 0 ≤ b
  · let Fx : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator
      (fun x : ℝ => ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-(3 * x))))
    let Gy : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator
      (fun y : ℝ => ENNReal.ofReal (Real.exp (-(2 * y))))
    have hpoint : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (jointPDF33 b p.1 p.2) = Fx p.1 * Gy p.2 := by
      intro p
      obtain ⟨x, y⟩ := p
      by_cases hx : 0 < x <;> by_cases hy : 0 < y
      · have hcond : 0 < x ∧ 0 < y := ⟨hx, hy⟩
        simp only [jointPDF33, if_pos hcond, Fx, Gy, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx),
          Set.indicator_of_mem (show y ∈ Set.Ioi (0:ℝ) from hy), Set.mem_Ioi]
        have hexp : Real.exp (-(3 * x) - 2 * y)
            = Real.exp (-(3 * x)) * Real.exp (-(2 * y)) := by
          rw [show -(3 * x) - 2 * y = -(3 * x) + -(2 * y) by ring, Real.exp_add]
        have hposx : 0 ≤ Real.exp (-(3 * x)) := (Real.exp_pos _).le
        rw [hexp, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hposx, mul_assoc]
      · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hy h.2
        simp only [jointPDF33, if_neg hcond, Fx, Gy, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx),
          Set.indicator_of_notMem (show y ∉ Set.Ioi (0:ℝ) from fun h => hy h), mul_zero]
        -- need show ofReal 0 =0; simp
        simp
      · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
        simp only [jointPDF33, if_neg hcond, Fx, Gy, Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from fun h => hx h),
          zero_mul]
        simp
      · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
        simp only [jointPDF33, if_neg hcond, Fx, Gy, Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from fun h => hx h),
          zero_mul, ENNReal.ofReal_zero]
    have hmeasFx : AEMeasurable Fx (volume : Measure ℝ) :=
      (measurable_ind_quad _ (measurable_const.mul
        (Measurable.ennreal_ofReal (by fun_prop : Measurable fun x : ℝ => Real.exp (-(3 * x)))))).aemeasurable
    have hmeasGy : AEMeasurable Gy (volume : Measure ℝ) :=
      (measurable_ind_quad _ (Measurable.ennreal_ofReal
        (by fun_prop : Measurable fun y : ℝ => Real.exp (-(2 * y))))).aemeasurable
    have hprod : (∫⁻ p : ℝ × ℝ, Fx p.1 * Gy p.2 ∂volume)
        = (∫⁻ x : ℝ, Fx x ∂volume) * ∫⁻ y : ℝ, Gy y ∂volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact lintegral_prod_mul hmeasFx hmeasGy
    have hxint : (∫⁻ x : ℝ, Fx x ∂volume) = ENNReal.ofReal (b / 3) := by
      simp only [Fx]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top, lintegral_exp_neg_mul_Ioi 3 (by norm_num)]
      rw [← ENNReal.ofReal_mul hb]
      congr 1; ring
    have hyint : (∫⁻ y : ℝ, Gy y ∂volume) = ENNReal.ofReal (1 / 2) := by
      simp only [Gy]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_exp_neg_mul_Ioi 2 (by norm_num)]
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (jointPDF33 b p.1 p.2) ∂volume
        = ∫⁻ p : ℝ × ℝ, Fx p.1 * Gy p.2 ∂volume := by
            apply lintegral_congr; intro p; exact hpoint p
      _ = (∫⁻ x : ℝ, Fx x ∂volume) * ∫⁻ y : ℝ, Gy y ∂volume := hprod
      _ = ENNReal.ofReal (b / 3) * ENNReal.ofReal (1 / 2) := by rw [hxint, hyint]
      _ = ENNReal.ofReal (b / 6) := by
            rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ b / 3)]
            congr 1; ring
  · have hbneg : b < 0 := lt_of_not_ge hb
    have hzero : ∀ p : ℝ × ℝ, ENNReal.ofReal (jointPDF33 b p.1 p.2) = 0 := by
      intro p
      obtain ⟨x, y⟩ := p
      by_cases hcond : 0 < x ∧ 0 < y
      · simp only [jointPDF33, if_pos hcond]
        apply ENNReal.ofReal_eq_zero.mpr
        have hexp : 0 < Real.exp (-(3 * x) - 2 * y) := Real.exp_pos _
        exact le_of_lt (mul_neg_of_neg_of_pos hbneg hexp)
      · simp only [jointPDF33, if_neg hcond]
        simp
    have hlin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (jointPDF33 b p.1 p.2) ∂volume = 0 := by
      simp [hzero]
    rw [hlin]
    have hb6 : b / 6 < 0 := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr (le_of_lt hb6)]


private lemma jointLaw33_eq_prod :
    jointLaw33 6 = (marginalXLaw33 6).prod (marginalYLaw33 6) := by
  have hmx_meas : Measurable (fun x : ℝ => marginalXPDF33 6 x) := by
    have hf : (fun x : ℝ => marginalXPDF33 6 x)
        = fun x : ℝ => if 0 < x then 3 * Real.exp (-(3 * x)) else 0 := by
      funext x; exact marginalX_6 x
    rw [hf]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hmy_meas : Measurable (fun y : ℝ => marginalYPDF33 6 y) := by
    have hf : (fun y : ℝ => marginalYPDF33 6 y)
        = fun y : ℝ => if 0 < y then 2 * Real.exp (-(2 * y)) else 0 := by
      funext y; exact marginalY_6 y
    rw [hf]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  unfold jointLaw33 marginalXLaw33 marginalYLaw33
  rw [prod_withDensity (Measurable.ennreal_ofReal hmx_meas)
    (Measurable.ennreal_ofReal hmy_meas)]
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hdens : (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF33 6 p.1 p.2))
      = fun p : ℝ × ℝ => ENNReal.ofReal (marginalXPDF33 6 p.1) *
          ENNReal.ofReal (marginalYPDF33 6 p.2) := by
    ext p
    obtain ⟨x, y⟩ := p
    by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · have hcond : 0 < x ∧ 0 < y := ⟨hx, hy⟩
      simp only [jointPDF33, if_pos hcond, marginalX_6, marginalY_6, if_pos hx, if_pos hy]
      have hexp : Real.exp (-(3 * x) - 2 * y)
          = Real.exp (-(3 * x)) * Real.exp (-(2 * y)) := by
        rw [show -(3 * x) - 2 * y = -(3 * x) + -(2 * y) by ring, Real.exp_add]
      rw [hexp]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.exp (-(3 * x)))]
      congr 1
      ring
    · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hy h.2
      simp [jointPDF33, hcond, marginalX_6, marginalY_6, hx, hy]
    · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
      simp [jointPDF33, hcond, marginalX_6, marginalY_6, hx, hy]
    · have hcond : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
      simp [jointPDF33, hcond, marginalX_6, marginalY_6, hx, hy]
  rw [hdens]


theorem p3_3_1 : p3_3_1_stmt := by
  intro b hb
  unfold IsJointDensity33 at hb
  rw [lintegral_joint_eq b] at hb
  have hb6 : b / 6 = 1 := ENNReal.ofReal_eq_one.mp hb
  linarith

theorem p3_3_2 : p3_3_2_stmt :=
  ⟨marginalX_6, marginalY_6, jointLaw33_eq_prod⟩

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2⟩

end

end awesome_exams.ma212.final.y2022_spring.p3_3
