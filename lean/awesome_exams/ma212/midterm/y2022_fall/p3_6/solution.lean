module

public import awesome_exams.ma212.midterm.y2022_fall.p3_6.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_6

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma jointPDF36_nonneg (A : ℝ) (hA : 0 ≤ A) (x y : ℝ) :
    0 ≤ jointPDF36 A x y := by
  unfold jointPDF36
  split_ifs with h
  · exact mul_nonneg hA (Real.exp_pos _).le
  · rfl

private lemma measurable_jointPDF36_y (A x : ℝ) :
    Measurable (fun y : ℝ => jointPDF36 A x y) := by
  unfold jointPDF36
  have hset : MeasurableSet {y : ℝ | 0 < y ∧ y < x} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  exact Measurable.ite hset (by fun_prop) measurable_const

private lemma measurable_jointPDF36_x (A y : ℝ) :
    Measurable (fun x : ℝ => jointPDF36 A x y) := by
  unfold jointPDF36
  have hset : MeasurableSet {x : ℝ | 0 < y ∧ y < x} := by
    by_cases hy : 0 < y
    · have h : {x : ℝ | 0 < y ∧ y < x} = Set.Ioi y := by
        ext x
        simp [hy]
      rw [h]
      exact measurableSet_Ioi
    · have h : {x : ℝ | 0 < y ∧ y < x} = ∅ := by
        ext x
        simp [hy]
      rw [h]
      exact MeasurableSet.empty
  exact Measurable.ite hset (by fun_prop) measurable_const

private lemma measurable_jointPDF36_pair (A : ℝ) :
    Measurable (fun p : ℝ × ℝ => jointPDF36 A p.1 p.2) := by
  unfold jointPDF36
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  exact Measurable.ite hset (by fun_prop) measurable_const

private lemma integral_exp_neg_Ioi (y : ℝ) :
    ∫ x in Set.Ioi y, Real.exp (-x) = Real.exp (-y) := by
  have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) y
  have hL : (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) = fun x => Real.exp (-x) := by
    funext x
    rw [neg_one_mul]
  rw [hL] at h
  have hR : -Real.exp ((-1 : ℝ) * y) / (-1) = Real.exp (-y) := by
    rw [neg_one_mul]
    ring
  rwa [hR] at h

private lemma integral_exp_neg_Ioc (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi a) volume := by
    have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
    have hL : (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) = fun x => Real.exp (-x) := by
      funext x
      rw [neg_one_mul]
    rwa [hL] at h
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_Ioi_sub_Ioi hint hab,
    integral_exp_neg_Ioi a, integral_exp_neg_Ioi b]

private lemma integral_exp_neg_two_Ioo (x : ℝ) (hx : 0 ≤ x) :
    ∫ y in Set.Ioo (0 : ℝ) x, Real.exp ((-2 : ℝ) * y) =
      (1 - Real.exp ((-2 : ℝ) * x)) / 2 := by
  have hint : IntegrableOn (fun y : ℝ => Real.exp ((-2 : ℝ) * y)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
  calc ∫ y in Set.Ioo (0 : ℝ) x, Real.exp ((-2 : ℝ) * y) ∂volume
      = ∫ y in Set.Ioc (0 : ℝ) x, Real.exp ((-2 : ℝ) * y) ∂volume :=
        (integral_Ioc_eq_integral_Ioo).symm
    _ = ∫ y in (0 : ℝ)..x, Real.exp ((-2 : ℝ) * y) :=
        (intervalIntegral.integral_of_le hx).symm
    _ = ∫ y in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * y) ∂volume -
          ∫ y in Set.Ioi x, Real.exp ((-2 : ℝ) * y) ∂volume :=
        (intervalIntegral.integral_Ioi_sub_Ioi hint hx).symm
    _ = (1 : ℝ) / 2 - Real.exp ((-2 : ℝ) * x) / 2 := by
        have h0 : ∫ y in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * y) ∂volume =
            (1 : ℝ) / 2 := by
          have h := integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
          have hval0 : -Real.exp ((-2 : ℝ) * 0) / (-2) = (1 : ℝ) / 2 := by
            simp only [mul_zero, Real.exp_zero]
            norm_num
          rw [hval0] at h
          simpa using h
        have hx' : ∫ y in Set.Ioi x, Real.exp ((-2 : ℝ) * y) ∂volume =
            Real.exp ((-2 : ℝ) * x) / 2 := by
          have h := integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) x
          have hvalx : -Real.exp ((-2 : ℝ) * x) / (-2) =
              Real.exp ((-2 : ℝ) * x) / 2 := by
            ring
          rw [hvalx] at h
          simpa using h
        rw [h0, hx']
    _ = (1 - Real.exp ((-2 : ℝ) * x)) / 2 := by
        ring

private lemma lintegral_jointPDF_y (A : ℝ) (hA : 0 ≤ A) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (jointPDF36 A x y) =
      if 0 < x then
        ENNReal.ofReal ((A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))
      else 0 := by
  by_cases hx : 0 < x
  · rw [if_pos hx]
    have hfun : (fun y : ℝ => ENNReal.ofReal (jointPDF36 A x y)) =
        (Set.Ioo (0 : ℝ) x).indicator
          (fun y => ENNReal.ofReal (A * Real.exp (-x) * Real.exp ((-2 : ℝ) * y))) := by
      funext y
      unfold jointPDF36
      by_cases hy : 0 < y ∧ y < x
      · have hmem : y ∈ Set.Ioo (0 : ℝ) x := by simpa [Set.mem_Ioo] using hy
        rw [if_pos hy, Set.indicator_of_mem hmem]
        congr 1
        have hexp : Real.exp (-(x + 2 * y)) =
            Real.exp (-x) * Real.exp ((-2 : ℝ) * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · have hmem : y ∉ Set.Ioo (0 : ℝ) x := by simpa [Set.mem_Ioo] using hy
        have hnot : ¬ (0 < y ∧ y < x) := by
          rintro ⟨h1, h2⟩
          exact hy ⟨h1, h2⟩
        rw [if_neg hnot, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
    rw [hfun, lintegral_indicator measurableSet_Ioo]
    have hbaseOn : IntegrableOn (fun y : ℝ => Real.exp ((-2 : ℝ) * y))
        (Set.Ioo (0 : ℝ) x) volume :=
      (integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0).mono_set
        Set.Ioo_subset_Ioi_self
    have hintOn : IntegrableOn
        (fun y : ℝ => A * Real.exp (-x) * Real.exp ((-2 : ℝ) * y))
        (Set.Ioo (0 : ℝ) x) volume :=
      hbaseOn.const_mul (A * Real.exp (-x))
    have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) x)]
        fun y => A * Real.exp (-x) * Real.exp ((-2 : ℝ) * y) := by
      filter_upwards with y
      exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
    have hconv := ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioo (0 : ℝ) x))
      (f := fun y : ℝ => A * Real.exp (-x) * Real.exp ((-2 : ℝ) * y))
      hintOn hnn
    rw [← hconv]
    congr 1
    rw [integral_const_mul, integral_exp_neg_two_Ioo x hx.le]
    ring
  · rw [if_neg hx]
    have hzero : ∀ y : ℝ, jointPDF36 A x y = 0 := by
      intro y
      unfold jointPDF36
      have hnot : ¬ (0 < y ∧ y < x) := by
        rintro ⟨hy, hlt⟩
        have : x ≤ 0 := le_of_not_gt hx
        linarith
      rw [if_neg hnot]
    simp [hzero]

private lemma marginalX36_eq (x : ℝ) :
    marginalX36 x =
      if 0 < x then
        (3 / 2 : ℝ) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x))
      else 0 := by
  unfold marginalX36
  by_cases hx : 0 < x
  · rw [if_pos hx]
    have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume]
        fun y => jointPDF36 3 x y := by
      filter_upwards with y
      exact jointPDF36_nonneg 3 (by norm_num) x y
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_jointPDF36_y 3 x).aestronglyMeasurable,
      lintegral_jointPDF_y 3 (by norm_num) x, if_pos hx]
    have h1pos : 0 < 1 - Real.exp ((-2 : ℝ) * x) := by
      apply sub_pos.mpr
      rw [Real.exp_lt_one_iff]
      linarith
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) h1pos.le)]
  · rw [if_neg hx]
    have hzero : ∀ y : ℝ, jointPDF36 3 x y = 0 := by
      intro y
      unfold jointPDF36
      have hnot : ¬ (0 < y ∧ y < x) := by
        rintro ⟨hy, hlt⟩
        have : x ≤ 0 := le_of_not_gt hx
        linarith
      rw [if_neg hnot]
    rw [show (fun y : ℝ => jointPDF36 3 x y) = fun _ => 0 by
      funext y
      exact hzero y]
    simp

private lemma lintegral_jointPDF_x (A : ℝ) (hA : 0 ≤ A) (y : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (jointPDF36 A x y) =
      if 0 < y then ENNReal.ofReal (A * Real.exp ((-3 : ℝ) * y)) else 0 := by
  by_cases hy : 0 < y
  · rw [if_pos hy]
    have hfun : (fun x : ℝ => ENNReal.ofReal (jointPDF36 A x y)) =
        (Set.Ioi y).indicator
          (fun x => ENNReal.ofReal (A * Real.exp ((-2 : ℝ) * y) * Real.exp (-x))) := by
      funext x
      unfold jointPDF36
      by_cases hxy : y < x
      · have hmem : x ∈ Set.Ioi y := hxy
        have hcond : 0 < y ∧ y < x := ⟨hy, hxy⟩
        rw [if_pos hcond, Set.indicator_of_mem hmem]
        congr 1
        have hexp : Real.exp (-(x + 2 * y)) =
            Real.exp ((-2 : ℝ) * y) * Real.exp (-x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · have hmem : x ∉ Set.Ioi y := hxy
        have hcond : ¬ (0 < y ∧ y < x) := by
          rintro ⟨_, hlt⟩
          exact hxy hlt
        rw [if_neg hcond, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
    rw [hfun, lintegral_indicator measurableSet_Ioi]
    have hbaseOn : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi y) volume := by
      have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) y
      have hL : (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) = fun x => Real.exp (-x) := by
        funext x
        rw [neg_one_mul]
      rwa [hL] at h
    have hintOn : IntegrableOn
        (fun x : ℝ => A * Real.exp ((-2 : ℝ) * y) * Real.exp (-x))
        (Set.Ioi y) volume :=
      hbaseOn.const_mul (A * Real.exp ((-2 : ℝ) * y))
    have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioi y)]
        fun x => A * Real.exp ((-2 : ℝ) * y) * Real.exp (-x) := by
      filter_upwards with x
      exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
    have hconv := ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioi y))
      (f := fun x : ℝ => A * Real.exp ((-2 : ℝ) * y) * Real.exp (-x))
      hintOn hnn
    rw [← hconv]
    congr 1
    rw [integral_const_mul, integral_exp_neg_Ioi y]
    have hexp : Real.exp ((-2 : ℝ) * y) * Real.exp (-y) =
        Real.exp ((-3 : ℝ) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc, hexp]
  · rw [if_neg hy]
    have hzero : ∀ x : ℝ, jointPDF36 A x y = 0 := by
      intro x
      unfold jointPDF36
      have hnot : ¬ (0 < y ∧ y < x) := by
        rintro ⟨hy', _⟩
        exact hy hy'
      rw [if_neg hnot]
    simp [hzero]

private lemma marginalY36_eq (y : ℝ) :
    marginalY36 y = if 0 < y then 3 * Real.exp ((-3 : ℝ) * y) else 0 := by
  unfold marginalY36
  by_cases hy : 0 < y
  · rw [if_pos hy]
    have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume]
        fun x => jointPDF36 3 x y := by
      filter_upwards with x
      exact jointPDF36_nonneg 3 (by norm_num) x y
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_jointPDF36_x 3 y).aestronglyMeasurable,
      lintegral_jointPDF_x 3 (by norm_num) y, if_pos hy]
    exact ENNReal.toReal_ofReal (le_of_lt (mul_pos (by norm_num) (Real.exp_pos _)))
  · rw [if_neg hy]
    have hzero : ∀ x : ℝ, jointPDF36 3 x y = 0 := by
      intro x
      unfold jointPDF36
      have hnot : ¬ (0 < y ∧ y < x) := by
        rintro ⟨hy', _⟩
        exact hy hy'
      rw [if_neg hnot]
    rw [show (fun x : ℝ => jointPDF36 3 x y) = fun _ => 0 by
      funext x
      exact hzero x]
    simp

private lemma condDensityYX36_eq (x : ℝ) (hx : 0 < x) (y : ℝ) :
    condDensityYX36 y x =
      if 0 < y ∧ y < x then
        2 * Real.exp ((-2 : ℝ) * y) / (1 - Real.exp ((-2 : ℝ) * x))
      else 0 := by
  have h1pos : 0 < 1 - Real.exp ((-2 : ℝ) * x) := by
    apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]
    linarith
  unfold condDensityYX36
  rw [marginalX36_eq x, if_pos hx]
  by_cases hxy : 0 < y ∧ y < x
  · rw [if_pos hxy]
    have hjoint : jointPDF36 3 x y =
        3 * Real.exp ((-2 : ℝ) * y) * Real.exp (-x) := by
      unfold jointPDF36
      rw [if_pos hxy]
      have hexp : Real.exp (-(x + 2 * y)) =
          Real.exp ((-2 : ℝ) * y) * Real.exp (-x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hjoint]
    have hexpne : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have hdenne : 1 - Real.exp ((-2 : ℝ) * x) ≠ 0 := ne_of_gt h1pos
    field_simp [hexpne, hdenne]
  · rw [if_neg hxy]
    have hjoint : jointPDF36 3 x y = 0 := by
      unfold jointPDF36
      rw [if_neg hxy]
    rw [hjoint]
    simp

private lemma condDensityXY36_eq (y : ℝ) (hy : 0 < y) (t : ℝ) :
    condDensityXY36 t y = if y < t then Real.exp (-(t - y)) else 0 := by
  unfold condDensityXY36
  rw [marginalY36_eq y, if_pos hy]
  by_cases hyt : y < t
  · rw [if_pos hyt]
    have hjoint : jointPDF36 3 t y = 3 * Real.exp (-(t + 2 * y)) := by
      unfold jointPDF36
      rw [if_pos ⟨hy, hyt⟩]
    rw [hjoint]
    have hexp : Real.exp (-(t + 2 * y)) =
        Real.exp (-(t - y)) * Real.exp ((-3 : ℝ) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    have h3 : Real.exp ((-3 : ℝ) * y) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h3]
  · rw [if_neg hyt]
    have hjoint : jointPDF36 3 t y = 0 := by
      unfold jointPDF36
      have hnot : ¬ (0 < y ∧ y < t) := by
        rintro ⟨_, hlt⟩
        exact hyt hlt
      rw [if_neg hnot]
    rw [hjoint]
    simp

private lemma condCDFXY36_eq (x y : ℝ) (hy : 0 < y) :
    condCDFXY36 x y =
      if y < x then 1 - Real.exp (-(x - y)) else 0 := by
  unfold condCDFXY36
  by_cases hxy : y < x
  · rw [if_pos hxy]
    have hcongr : ∫ t in Set.Ioc y x, condDensityXY36 t y ∂volume =
        ∫ t in Set.Ioc y x, Real.exp (-(t - y)) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only
      have hyt : y < t := (Set.mem_Ioc.mp ht).1
      rw [condDensityXY36_eq y hy t, if_pos hyt]
    rw [hcongr]
    have hcongr2 : ∫ t in Set.Ioc y x, Real.exp (-(t - y)) ∂volume =
        ∫ t in Set.Ioc y x, Real.exp y * Real.exp (-t) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hcongr2, integral_const_mul, integral_exp_neg_Ioc y x hxy.le]
    have h1 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h2 : Real.exp y * Real.exp (-x) = Real.exp (-(x - y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_sub, h1, h2]
  · rw [if_neg hxy]
    have hempty : Set.Ioc y x = ∅ := by
      ext t
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro h
      have hxle : x ≤ y := le_of_not_gt hxy
      linarith [h.1, h.2]
    rw [hempty]
    simp

private lemma jointMeasure36_total_of_nonneg (A : ℝ) (hA : 0 ≤ A) :
    jointMeasure36 A Set.univ = ENNReal.ofReal (A / 3) := by
  unfold jointMeasure36
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [lintegral_prod _ (Measurable.ennreal_ofReal (measurable_jointPDF36_pair A)).aemeasurable]
  simp_rw [lintegral_jointPDF_y A hA]
  have hfun : (fun x : ℝ =>
      if 0 < x then
        ENNReal.ofReal ((A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))
      else 0) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x => ENNReal.ofReal ((A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))) := by
    funext x
    by_cases hx : 0 < x
    · rw [if_pos hx, Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
    · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
  rw [hfun, lintegral_indicator measurableSet_Ioi]
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    have hL : (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) = fun x => Real.exp (-x) := by
      funext x
      rw [neg_one_mul]
    rwa [hL] at h
  have h3 : IntegrableOn (fun x : ℝ => Real.exp ((-3 : ℝ) * x))
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (a := (-3 : ℝ)) (by norm_num) 0
  have hintOn : IntegrableOn
      (fun x : ℝ => (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) volume := by
    have hEq : (fun x : ℝ => (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x))) =
        fun x => (A / 2) * (Real.exp (-x) - Real.exp ((-3 : ℝ) * x)) := by
      funext x
      have hx3 : Real.exp (-x) * Real.exp ((-2 : ℝ) * x) = Real.exp ((-3 : ℝ) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x))
          = (A / 2) * (Real.exp (-x) - Real.exp (-x) * Real.exp ((-2 : ℝ) * x)) := by ring
        _ = (A / 2) * (Real.exp (-x) - Real.exp ((-3 : ℝ) * x)) := by rw [hx3]
    rw [hEq]
    exact (h1.sub h3).const_mul (A / 2)
  have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x => (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hx
    have h1pos : 0 < 1 - Real.exp ((-2 : ℝ) * x) := by
      apply sub_pos.mpr
      rw [Real.exp_lt_one_iff]
      linarith
    exact mul_nonneg
      (mul_nonneg (div_nonneg hA (by norm_num)) (Real.exp_pos _).le) h1pos.le
  have hconv := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ => (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))
    hintOn hnn
  rw [← hconv]
  congr 1
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ),
        (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)) ∂volume =
      ∫ x in Set.Ioi (0 : ℝ),
        (A / 2) * (Real.exp (-x) - Real.exp ((-3 : ℝ) * x)) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    have hx3 : Real.exp (-x) * Real.exp ((-2 : ℝ) * x) = Real.exp ((-3 : ℝ) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (A / 2) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x))
        = (A / 2) * (Real.exp (-x) - Real.exp (-x) * Real.exp ((-2 : ℝ) * x)) := by ring
      _ = (A / 2) * (Real.exp (-x) - Real.exp ((-3 : ℝ) * x)) := by rw [hx3]
  rw [hint_eq, integral_const_mul, integral_sub h1 h3, integral_exp_neg_Ioi 0]
  have h3val : ∫ x in Set.Ioi (0 : ℝ), Real.exp ((-3 : ℝ) * x) ∂volume = (1 : ℝ) / 3 := by
    have h := integral_exp_mul_Ioi (a := (-3 : ℝ)) (by norm_num) 0
    have hval : -Real.exp ((-3 : ℝ) * 0) / (-3) = (1 : ℝ) / 3 := by
      simp only [mul_zero, Real.exp_zero]
      norm_num
    rw [hval] at h
    simpa using h
  rw [h3val]
  norm_num
  ring

private lemma jointMeasure36_total (A : ℝ) :
    jointMeasure36 A Set.univ = if 0 ≤ A then ENNReal.ofReal (A / 3) else 0 := by
  by_cases hA : 0 ≤ A
  · rw [if_pos hA]
    exact jointMeasure36_total_of_nonneg A hA
  · rw [if_neg hA]
    have hAneg : A < 0 := lt_of_not_ge hA
    unfold jointMeasure36
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hzero : ∀ p : ℝ × ℝ, ENNReal.ofReal (jointPDF36 A p.1 p.2) = 0 := by
      intro p
      unfold jointPDF36
      split_ifs with h
      · have hneg : A * Real.exp (-(p.1 + 2 * p.2)) < 0 :=
          mul_neg_of_neg_of_pos hAneg (Real.exp_pos _)
        exact ENNReal.ofReal_of_nonpos (le_of_lt hneg)
      · simp
    simp [hzero]

private lemma jointMeasure36_isProb_iff (A : ℝ) :
    IsProbabilityMeasure (jointMeasure36 A) ↔ A = 3 := by
  rw [isProbabilityMeasure_iff, jointMeasure36_total]
  by_cases hA : 0 ≤ A
  · rw [if_pos hA, ENNReal.ofReal_eq_one]
    constructor <;> intro h <;> linarith
  · rw [if_neg hA]
    constructor
    · intro h
      exact absurd h zero_ne_one
    · intro h
      linarith

private lemma jointMeasure36_three_prob : IsProbabilityMeasure (jointMeasure36 3) :=
  (jointMeasure36_isProb_iff 3).mpr rfl

theorem p3_6_1 : p3_6_1_stmt :=
  ⟨jointMeasure36_three_prob, jointMeasure36_isProb_iff⟩

theorem p3_6_2 : p3_6_2_stmt := by
  constructor
  · intro x hx
    rw [marginalX36_eq x, if_pos hx]
  · intro x y hx
    rw [condDensityYX36_eq x hx y]

theorem p3_6_3 : p3_6_3_stmt := by
  constructor
  · intro y hy
    rw [marginalY36_eq y, if_pos hy]
  · intro x y hy
    rw [condCDFXY36_eq x y hy]

private lemma jointMeasure36_fst_Iic_one_pos :
    0 < jointMeasure36 3 ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ)) := by
  unfold jointMeasure36
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  have hmeas : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ)) :=
    measurable_fst measurableSet_Iic
  rw [withDensity_apply _ hmeas]
  have hset : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ) = Set.Iic (1 : ℝ) ×ˢ Set.univ := by
    ext p
    simp
  rw [hset]
  have hf : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 3 p.1 p.2))
      ((volume.prod volume).restrict (Set.Iic (1 : ℝ) ×ˢ Set.univ)) :=
    (Measurable.ennreal_ofReal (measurable_jointPDF36_pair 3)).aemeasurable.restrict
  rw [setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 3 p.1 p.2)) hf]
  simp only [setLIntegral_univ]
  simp_rw [lintegral_jointPDF_y 3 (by norm_num)]
  let g : ℝ → ℝ≥0∞ := fun x =>
    if 0 < x then
      ENNReal.ofReal ((3 / 2 : ℝ) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)))
    else 0
  change 0 < ∫⁻ x in Set.Iic (1 : ℝ), g x ∂volume
  have hg : Measurable g := by
    unfold g
    exact Measurable.ite measurableSet_Ioi
      (Measurable.ennreal_ofReal (by fun_prop)) measurable_const
  rw [setLIntegral_pos_iff hg]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Set.Iic (1 : ℝ) := by
    intro x hx
    rw [Set.mem_Ioo] at hx
    have hxpos : 0 < x := hx.1
    have hxle : x ≤ 1 := hx.2.le
    have hlt : Real.exp ((-2 : ℝ) * x) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h1pos : 0 < 1 - Real.exp ((-2 : ℝ) * x) := sub_pos.mpr hlt
    have hvalpos : 0 < (3 / 2 : ℝ) * Real.exp (-x) * (1 - Real.exp ((-2 : ℝ) * x)) :=
      mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) h1pos
    refine ⟨?_, hxle⟩
    simp only [Function.mem_support, g, if_pos hxpos]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hvalpos)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  simp

private lemma jointMeasure36_snd_Ioi_one_pos :
    0 < jointMeasure36 3 ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ)) := by
  unfold jointMeasure36
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  have hmeas : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ)) :=
    measurable_snd measurableSet_Ioi
  rw [withDensity_apply _ hmeas]
  have hset : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ) = Set.univ ×ˢ Set.Ioi (1 : ℝ) := by
    ext p
    simp
  rw [hset]
  have hf : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 3 p.1 p.2))
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (1 : ℝ))) :=
    (Measurable.ennreal_ofReal (measurable_jointPDF36_pair 3)).aemeasurable.restrict
  rw [setLIntegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 3 p.1 p.2)) hf]
  simp_rw [setLIntegral_univ, lintegral_jointPDF_x 3 (by norm_num)]
  let h : ℝ → ℝ≥0∞ := fun y =>
    if 0 < y then ENNReal.ofReal (3 * Real.exp ((-3 : ℝ) * y)) else 0
  change 0 < ∫⁻ y in Set.Ioi (1 : ℝ), h y ∂volume
  have hh : Measurable h := by
    unfold h
    exact Measurable.ite measurableSet_Ioi
      (Measurable.ennreal_ofReal (by fun_prop)) measurable_const
  rw [setLIntegral_pos_iff hh]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Function.support h ∩ Set.Ioi (1 : ℝ) := by
    intro y hy
    have hy1 : 1 < y := hy
    have hypos : 0 < y := by linarith
    refine ⟨?_, hy⟩
    simp only [Function.mem_support, h, if_pos hypos]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (mul_pos (by norm_num) (Real.exp_pos ((-3 : ℝ) * y))))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma jointMeasure36_inter_zero :
    jointMeasure36 3
      ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ) ∩
        (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ)) = 0 := by
  unfold jointMeasure36
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  have hmeas : MeasurableSet
      ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ) ∩
        (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ)) :=
    (measurable_fst measurableSet_Iic).inter (measurable_snd measurableSet_Ioi)
  rw [withDensity_apply _ hmeas]
  apply setLIntegral_eq_zero hmeas
  intro p hp
  dsimp only
  have hp' : p.1 ≤ 1 ∧ 1 < p.2 := hp
  have hnot : ¬ (0 < p.2 ∧ p.2 < p.1) := by
    rintro ⟨_, hlt⟩
    linarith [hp'.1, hp'.2]
  unfold jointPDF36
  rw [if_neg hnot]
  simp

private lemma not_indep_fst_snd :
    ¬ ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1)
      (fun p : ℝ × ℝ => p.2) (jointMeasure36 3) := by
  intro hInd
  haveI : IsProbabilityMeasure (jointMeasure36 3) := jointMeasure36_three_prob
  have hA := jointMeasure36_fst_Iic_one_pos
  have hB := jointMeasure36_snd_Ioi_one_pos
  have hEq := hInd.measure_inter_preimage_eq_mul
    (s := Set.Iic (1 : ℝ)) (t := Set.Ioi (1 : ℝ))
    measurableSet_Iic measurableSet_Ioi
  rw [jointMeasure36_inter_zero] at hEq
  have hprod : 0 < jointMeasure36 3 ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (1 : ℝ)) *
      jointMeasure36 3 ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ)) :=
    ENNReal.mul_pos (ne_of_gt hA) (ne_of_gt hB)
  exact (ne_of_gt hprod) hEq.symm

private lemma jointPDF36_mismatch :
    ∃ x y : ℝ, jointPDF36 3 x y ≠ marginalX36 x * marginalY36 y := by
  refine ⟨1, 2, ?_⟩
  have hjoint : jointPDF36 3 1 2 = 0 := by
    unfold jointPDF36
    have hnot : ¬ (0 < (2 : ℝ) ∧ (2 : ℝ) < 1) := by norm_num
    rw [if_neg hnot]
  have hmx : marginalX36 1 =
      (3 / 2 : ℝ) * Real.exp (-1) * (1 - Real.exp ((-2 : ℝ) * 1)) := by
    rw [marginalX36_eq 1, if_pos (by norm_num)]
  have hmy : marginalY36 2 = 3 * Real.exp ((-3 : ℝ) * 2) := by
    rw [marginalY36_eq 2, if_pos (by norm_num)]
  have hprodpos : 0 < marginalX36 1 * marginalY36 2 := by
    rw [hmx, hmy]
    have h1pos : 0 < 1 - Real.exp ((-2 : ℝ) * 1) := by
      apply sub_pos.mpr
      rw [Real.exp_lt_one_iff]
      norm_num
    apply mul_pos
    · exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) h1pos
    · exact mul_pos (by norm_num) (Real.exp_pos _)
  rw [hjoint]
  exact ne_of_lt hprodpos

theorem p3_6_4 : p3_6_4_stmt :=
  ⟨not_indep_fst_snd, jointPDF36_mismatch⟩

theorem p3_6 : p3_6_stmt :=
  ⟨p3_6_1, p3_6_2, p3_6_3, p3_6_4⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_6
