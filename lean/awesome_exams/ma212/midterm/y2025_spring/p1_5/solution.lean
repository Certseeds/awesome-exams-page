module

public import awesome_exams.ma212.midterm.y2025_spring.p1_5.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_5

open MeasureTheory

@[expose] public section

private lemma lintegral_exp_neg_Ioi (c : ℝ) :
    ∫⁻ y in Set.Ioi c, ENNReal.ofReal (Real.exp (-y)) =
      ENNReal.ofReal (Real.exp (-c)) := by
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Set.Ioi c) volume :=
    integrableOn_exp_neg_Ioi c
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] (fun y : ℝ => Real.exp (-y)) :=
    ae_of_all _ (fun y => (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_neg_Ioi]

private lemma marginalX15_eq (x : ℝ) :
    marginalX15 x = if 0 < x then Real.exp (-x) else 0 := by
  unfold marginalX15
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hfun : (fun y : ℝ => jointPDF15 x y) =
        Set.indicator (Set.Ioi x) (fun y : ℝ => Real.exp (-y)) := by
      funext y
      unfold jointPDF15
      by_cases hy : x < y
      · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hy)]
      · rw [ite_eq_right (by intro h; exact hy h.2),
          Set.indicator_of_notMem (by simpa using hy)]
    rw [hfun, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]
  · rw [ite_eq_right hx]
    have hfun : (fun y : ℝ => jointPDF15 x y) = fun _ => 0 := by
      funext y
      unfold jointPDF15
      rw [ite_eq_right (by intro h; exact hx h.1)]
    rw [hfun, integral_zero]

private lemma jointMeasure15_prob : IsProbabilityMeasure jointMeasure15 := by
  constructor
  unfold jointMeasure15
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hfm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF15 p.1 p.2)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by measurability
    have hfexp : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2)) := by fun_prop
    unfold jointPDF15
    exact Measurable.ennreal_ofReal (Measurable.ite hset hfexp measurable_const)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [lintegral_prod _ hfm.aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (jointPDF15 x y) =
      if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0 := by
    intro x
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]
      have hfun : (fun y : ℝ => ENNReal.ofReal (jointPDF15 x y)) =
          Set.indicator (Set.Ioi x) (fun y : ℝ => ENNReal.ofReal (Real.exp (-y))) := by
        funext y
        unfold jointPDF15
        by_cases hy : x < y
        · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hy)]
        · rw [ite_eq_right (by intro h; exact hy h.2),
            Set.indicator_of_notMem (by simpa using hy), ENNReal.ofReal_zero]
      rw [hfun, lintegral_indicator measurableSet_Ioi, lintegral_exp_neg_Ioi x]
    · rw [ite_eq_right hx]
      have hfun : (fun y : ℝ => ENNReal.ofReal (jointPDF15 x y)) = fun _ => 0 := by
        funext y
        unfold jointPDF15
        rw [ite_eq_right (by intro h; exact hx h.1), ENNReal.ofReal_zero]
      rw [hfun, lintegral_zero]
  simp_rw [hinner]
  have hfun : (fun x : ℝ => if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by
    funext x
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, Set.indicator_of_mem (by simpa using hx)]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
  rw [hfun, lintegral_indicator measurableSet_Ioi, lintegral_exp_neg_Ioi 0]
  simp

private lemma condDensityYX15_eq (y x : ℝ) (hx : 0 < x) :
    condDensityYX15 y x = if x < y then Real.exp (-(y - x)) else 0 := by
  unfold condDensityYX15
  rw [marginalX15_eq x, ite_eq_left hx]
  by_cases hy : x < y
  · rw [ite_eq_left hy]
    unfold jointPDF15
    rw [ite_eq_left ⟨hx, hy⟩]
    rw [show Real.exp (-y) / Real.exp (-x) = Real.exp (-(y - x)) by
      rw [← Real.exp_sub]
      congr 1
      ring]
  · rw [ite_eq_right hy]
    unfold jointPDF15
    rw [ite_eq_right (by intro h; exact hy h.2)]
    exact zero_div _

theorem p1_5 : p1_5_stmt := by
  refine ⟨jointMeasure15_prob, marginalX15_eq, ?_⟩
  intro x y hx
  exact condDensityYX15_eq y x hx

end

end awesome_exams.ma212.midterm.y2025_spring.p1_5
