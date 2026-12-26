module

public import awesome_exams.ma212.midterm.y2025_spring.p2_6.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_6

open MeasureTheory

@[expose] public section

private lemma integral_exp_neg_mul_Ioi {r c : ℝ} (hr : 0 < r) :
    ∫ y in Set.Ioi c, Real.exp (-(r * y)) = Real.exp (-(r * c)) / r := by
  have h := integral_exp_mul_Ioi (a := -r) (by linarith : -r < 0) c
  have hfn : (fun y : ℝ => Real.exp (-(r * y))) = fun y : ℝ => Real.exp ((-r) * y) := by
    funext y
    congr 1
    ring
  rw [hfn, h, show (-r) * c = -(r * c) by ring]
  field_simp [hr.ne']

private lemma lintegral_exp_neg_mul_Ioi {r c : ℝ} (hr : 0 < r) :
    ∫⁻ y in Set.Ioi c, ENNReal.ofReal (Real.exp (-(r * y))) =
      ENNReal.ofReal (Real.exp (-(r * c)) / r) := by
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-(r * y))) (Set.Ioi c) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -r) (by linarith : -r < 0) c
    simpa [neg_mul] using h
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] (fun y : ℝ => Real.exp (-(r * y))) :=
    ae_of_all _ (fun y => (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_neg_mul_Ioi hr]

private lemma marginalX26_eq (x : ℝ) :
    marginalX26 x = if 0 < x then 3 * Real.exp (-(3 * x)) else 0 := by
  unfold marginalX26
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hfun : (fun y : ℝ => jointPDF26 x y) =
        Set.indicator (Set.Ioi x) (fun y : ℝ => 6 * Real.exp (-x) * Real.exp (-(2 * y))) := by
      funext y
      unfold jointPDF26
      by_cases hy : x < y
      · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hy)]
      · rw [ite_eq_right (by intro h; exact hy h.2),
          Set.indicator_of_notMem (by simpa using hy)]
    rw [hfun, integral_indicator measurableSet_Ioi]
    rw [show ∫ y in Set.Ioi x, (6 * Real.exp (-x) * Real.exp (-(2 * y))) =
        6 * Real.exp (-x) * ∫ y in Set.Ioi x, Real.exp (-(2 * y)) by
      rw [integral_const_mul]]
    rw [integral_exp_neg_mul_Ioi (r := 2) (c := x) (by norm_num)]
    have harg : -x + -(2 * x) = -(3 * x) := by ring
    calc
      6 * Real.exp (-x) * (Real.exp (-(2 * x)) / 2)
          = 3 * (Real.exp (-x) * Real.exp (-(2 * x))) := by ring
      _ = 3 * Real.exp (-x + -(2 * x)) := by rw [Real.exp_add]
      _ = 3 * Real.exp (-(3 * x)) := by rw [harg]
  · rw [ite_eq_right hx]
    have hfun : (fun y : ℝ => jointPDF26 x y) = fun _ => 0 := by
      funext y
      unfold jointPDF26
      rw [ite_eq_right (by intro h; exact hx h.1)]
    rw [hfun, integral_zero]

private lemma jointMeasure26_prob : IsProbabilityMeasure jointMeasure26 := by
  constructor
  unfold jointMeasure26
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hfm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF26 p.1 p.2)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by measurability
    have hfexp : Measurable (fun p : ℝ × ℝ => 6 * Real.exp (-p.1) * Real.exp (-(2 * p.2))) := by
      fun_prop
    unfold jointPDF26
    exact Measurable.ennreal_ofReal (Measurable.ite hset hfexp measurable_const)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [lintegral_prod _ hfm.aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (jointPDF26 x y) =
      if 0 < x then ENNReal.ofReal (3 * Real.exp (-(3 * x))) else 0 := by
    intro x
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]
      have hfun : (fun y : ℝ => ENNReal.ofReal (jointPDF26 x y)) =
          Set.indicator (Set.Ioi x)
            (fun y : ℝ => ENNReal.ofReal (6 * Real.exp (-x) * Real.exp (-(2 * y)))) := by
        funext y
        unfold jointPDF26
        by_cases hy : x < y
        · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hy)]
        · rw [ite_eq_right (by intro h; exact hy h.2),
            Set.indicator_of_notMem (by simpa using hy), ENNReal.ofReal_zero]
      rw [hfun, lintegral_indicator measurableSet_Ioi]
      have hpt : ∀ y : ℝ, ENNReal.ofReal (6 * Real.exp (-x) * Real.exp (-(2 * y))) =
          ENNReal.ofReal (6 * Real.exp (-x)) * ENNReal.ofReal (Real.exp (-(2 * y))) := by
        intro y
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 6 * Real.exp (-x))]
      simp_rw [hpt]
      rw [lintegral_const_mul (ENNReal.ofReal (6 * Real.exp (-x))) (by fun_prop)]
      rw [lintegral_exp_neg_mul_Ioi (r := 2) (c := x) (by norm_num)]
      have hmul : ENNReal.ofReal (6 * Real.exp (-x)) *
          ENNReal.ofReal (Real.exp (-(2 * x)) / 2) =
            ENNReal.ofReal (3 * Real.exp (-(3 * x))) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 6 * Real.exp (-x))]
        congr 1
        have harg : -x + -(2 * x) = -(3 * x) := by ring
        calc
          (6 * Real.exp (-x)) * (Real.exp (-(2 * x)) / 2)
              = 3 * (Real.exp (-x) * Real.exp (-(2 * x))) := by ring
          _ = 3 * Real.exp (-x + -(2 * x)) := by rw [Real.exp_add]
          _ = 3 * Real.exp (-(3 * x)) := by rw [harg]
      rw [hmul]
    · rw [ite_eq_right hx]
      have hfun : (fun y : ℝ => ENNReal.ofReal (jointPDF26 x y)) = fun _ => 0 := by
        funext y
        unfold jointPDF26
        rw [ite_eq_right (by intro h; exact hx h.1), ENNReal.ofReal_zero]
      rw [hfun, lintegral_zero]
  simp_rw [hinner]
  have hfun : (fun x : ℝ => if 0 < x then ENNReal.ofReal (3 * Real.exp (-(3 * x))) else 0) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun x : ℝ => ENNReal.ofReal (3 * Real.exp (-(3 * x)))) := by
    funext x
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, Set.indicator_of_mem (by simpa using hx)]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
  rw [hfun, lintegral_indicator measurableSet_Ioi]
  have hpt : ∀ x : ℝ, ENNReal.ofReal (3 * Real.exp (-(3 * x))) =
      ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (Real.exp (-(3 * x))) := by
    intro x
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hpt]
  rw [lintegral_const_mul (ENNReal.ofReal (3 : ℝ)) (by fun_prop)]
  rw [lintegral_exp_neg_mul_Ioi (r := 3) (c := 0) (by norm_num)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma condDensityYX26_eq (y x : ℝ) (hx : 0 < x) :
    condDensityYX26 y x = if x < y then 2 * Real.exp (-(2 * (y - x))) else 0 := by
  unfold condDensityYX26
  rw [marginalX26_eq x, ite_eq_left hx]
  have hden : 3 * Real.exp (-(3 * x)) ≠ 0 := by positivity
  by_cases hy : x < y
  · rw [ite_eq_left hy]
    unfold jointPDF26
    rw [ite_eq_left ⟨hx, hy⟩]
    have harg : -x + -(2 * y) = -(2 * (y - x)) + -(3 * x) := by ring
    calc
      (6 * Real.exp (-x) * Real.exp (-(2 * y))) / (3 * Real.exp (-(3 * x)))
          = 2 * (Real.exp (-x) * Real.exp (-(2 * y))) / Real.exp (-(3 * x)) := by
            field_simp [hden]
            norm_num
      _ = 2 * Real.exp (-x + -(2 * y)) / Real.exp (-(3 * x)) := by
            rw [Real.exp_add]
      _ = 2 * Real.exp (-(2 * (y - x)) + -(3 * x)) / Real.exp (-(3 * x)) := by
            rw [harg]
      _ = 2 * (Real.exp (-(2 * (y - x))) * Real.exp (-(3 * x))) /
            Real.exp (-(3 * x)) := by rw [Real.exp_add]
      _ = 2 * Real.exp (-(2 * (y - x))) := by field_simp [(Real.exp_pos _).ne']
  · rw [ite_eq_right hy]
    unfold jointPDF26
    rw [ite_eq_right (by intro h; exact hy h.2)]
    exact zero_div _

theorem p2_6 : p2_6_stmt := by
  refine ⟨jointMeasure26_prob, marginalX26_eq, ?_⟩
  intro x y hx
  exact condDensityYX26_eq y x hx

end

end awesome_exams.ma212.midterm.y2025_spring.p2_6
