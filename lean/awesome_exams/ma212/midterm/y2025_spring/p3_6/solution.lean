module

public import awesome_exams.ma212.midterm.y2025_spring.p3_6.statement
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

private lemma expMeasure_Iic_real {r x : ℝ} (hr : 0 < r) :
    (ProbabilityTheory.expMeasure r).real (Set.Iic x) =
      if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0 := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have h := ProbabilityTheory.cdf_expMeasure_eq hr x
  rw [ProbabilityTheory.cdf_eq_real] at h
  exact h

private lemma integral_exp_neg_mul_Ioi {r c : ℝ} (hr : 0 < r) :
    ∫ y in Set.Ioi c, Real.exp (-(r * y)) = Real.exp (-(r * c)) / r := by
  have h := integral_exp_mul_Ioi (a := -r) (by linarith : -r < 0) c
  have hfn : (fun y : ℝ => Real.exp (-(r * y))) = fun y : ℝ => Real.exp ((-r) * y) := by
    funext y
    congr 1
    ring
  rw [hfn, h, show (-r) * c = -(r * c) by ring]
  field_simp [hr.ne']

private lemma expMeasure_Ioo_real {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    (ProbabilityTheory.expMeasure r).real (Set.Ioo a b) =
      Real.exp (-(r * a)) - Real.exp (-(r * b)) := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  haveI : NullSingletonClass (ProbabilityTheory.expMeasure r) := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    infer_instance
  have hreal := measureReal_congr (μ := ProbabilityTheory.expMeasure r)
    (Ioo_ae_eq_Ioc (a := a) (b := b))
  rw [show (ProbabilityTheory.expMeasure r).real (Set.Ioo a b) =
      (ProbabilityTheory.expMeasure r).real (Set.Ioc a b) from hreal]
  have hset : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, not_le.mpr h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_le.mp h2, h1⟩
  rw [hset, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic]
  rw [expMeasure_Iic_real hr, expMeasure_Iic_real hr]
  have hb : 0 ≤ b := le_trans ha hab
  rw [ite_eq_left hb, ite_eq_left ha]
  ring

private lemma cdf36_eq (x y : ℝ) : cdf36 x y = cdfFormula36 1 x y := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 3) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  unfold cdf36 cdfFormula36 pair36
  have hset : {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} =
      Set.Iic x ×ˢ Set.Iic y := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic]
  rw [hset, measureReal_prod_prod, expMeasure_Iic_real (by norm_num : (0 : ℝ) < 2),
    expMeasure_Iic_real (by norm_num : (0 : ℝ) < 3)]
  have hzero : ∀ (r t : ℝ), 0 < r → ¬ 0 < t →
      (if 0 ≤ t then 1 - Real.exp (-(r * t)) else 0) = 0 := by
    intro r t hr ht
    by_cases ht0 : 0 ≤ t
    · have hteq : t = 0 := le_antisymm (le_of_not_gt ht) ht0
      rw [ite_eq_left ht0, hteq]
      simp
    · rw [ite_eq_right ht0]
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · simp [hx, hy, hx.le, hy.le]
    · have hfacy := hzero 3 y (by norm_num) hy
      simp [hx.le, hfacy, hy]
  · have hfacx := hzero 2 x (by norm_num) hx
    simp [hfacx, hx]

private lemma ae_coord_ne_zero :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  rw [ae_iff]
  have hsub : {p : ℝ × ℝ | ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)} ⊆
      ({0} : Set ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ ({0} : Set ℝ) := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    by_cases h1 : p.1 = 0
    · exact Or.inl ⟨h1, Set.mem_univ _⟩
    · have h2 : p.2 = 0 := by
        by_contra h2
        exact hp ⟨h1, h2⟩
      exact Or.inr ⟨Set.mem_univ _, h2⟩
  apply measure_mono_null hsub
  apply measure_union_null
  · rw [Measure.prod_prod, Real.volume_singleton]
    simp
  · rw [Measure.prod_prod, Real.volume_singleton]
    simp

private lemma gammaPDF_one_two_eq (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDF 1 2 x = ENNReal.ofReal (2 * Real.exp (-(2 * x))) := by
  rw [ProbabilityTheory.gammaPDF_eq, ite_eq_left hx]
  congr 1
  rw [Real.Gamma_one, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one]
  ring

private lemma gammaPDF_one_three_eq (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDF 1 3 x = ENNReal.ofReal (3 * Real.exp (-(3 * x))) := by
  rw [ProbabilityTheory.gammaPDF_eq, ite_eq_left hx]
  congr 1
  rw [Real.Gamma_one, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one]
  ring

private lemma density36_ae :
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 p.1 p.2)) =ᵐ[volume.prod volume]
      (fun p : ℝ × ℝ => ProbabilityTheory.gammaPDF 1 2 p.1 *
        ProbabilityTheory.gammaPDF 1 3 p.2) := by
  filter_upwards [ae_coord_ne_zero] with p hp
  have h1ne : p.1 ≠ 0 := hp.1
  have h2ne : p.2 ≠ 0 := hp.2
  by_cases hx : 0 < p.1
  · by_cases hy : 0 < p.2
    · unfold jointPDF36
      rw [ite_eq_left ⟨hx, hy⟩, gammaPDF_one_two_eq p.1 hx.le,
        gammaPDF_one_three_eq p.2 hy.le,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(2 * p.1)))]
      congr 1
      have hexp : Real.exp (-(2 * p.1 + 3 * p.2)) =
          Real.exp (-(2 * p.1)) * Real.exp (-(3 * p.2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    · have hylt : p.2 < 0 := lt_of_le_of_ne (le_of_not_gt hy) h2ne
      unfold jointPDF36
      rw [ite_eq_right (by intro h; exact hy h.2), ENNReal.ofReal_zero,
        ProbabilityTheory.gammaPDF_of_neg hylt]
      simp
  · have hxlt : p.1 < 0 := lt_of_le_of_ne (le_of_not_gt hx) h1ne
    unfold jointPDF36
    rw [ite_eq_right (by intro h; exact hx h.1), ENNReal.ofReal_zero,
      ProbabilityTheory.gammaPDF_of_neg hxlt]
    simp

private lemma jointMeasure36_eq_pair : jointMeasure36 = pair36 := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 3) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  unfold jointMeasure36 pair36 ProbabilityTheory.expMeasure
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [show ProbabilityTheory.gammaMeasure 1 2 =
      volume.withDensity (ProbabilityTheory.gammaPDF 1 2) from rfl,
    show ProbabilityTheory.gammaMeasure 1 3 =
      volume.withDensity (ProbabilityTheory.gammaPDF 1 3) from rfl]
  have hg2 : Measurable (ProbabilityTheory.gammaPDF 1 2) :=
    Measurable.ennreal_ofReal (ProbabilityTheory.measurable_gammaPDFReal 1 2)
  have hg3 : Measurable (ProbabilityTheory.gammaPDF 1 3) :=
    Measurable.ennreal_ofReal (ProbabilityTheory.measurable_gammaPDFReal 1 3)
  rw [prod_withDensity hg2 hg3]
  exact withDensity_congr_ae density36_ae

private lemma marginalX36_eq (x : ℝ) :
    marginalX36 x = if 0 < x then 2 * Real.exp (-(2 * x)) else 0 := by
  unfold marginalX36
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hfun : (fun y : ℝ => jointPDF36 x y) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun y : ℝ => 6 * Real.exp (-(2 * x)) * Real.exp (-(3 * y))) := by
      funext y
      unfold jointPDF36
      by_cases hy : 0 < y
      · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hy)]
        have hexp : Real.exp (-(2 * x + 3 * y)) =
            Real.exp (-(2 * x)) * Real.exp (-(3 * y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · rw [ite_eq_right (by intro h; exact hy h.2),
          Set.indicator_of_notMem (by simpa using hy)]
    rw [hfun, integral_indicator measurableSet_Ioi]
    rw [show ∫ y in Set.Ioi (0 : ℝ), (6 * Real.exp (-(2 * x)) * Real.exp (-(3 * y))) =
        6 * Real.exp (-(2 * x)) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(3 * y)) by
      rw [integral_const_mul]]
    rw [integral_exp_neg_mul_Ioi (r := 3) (c := 0) (by norm_num)]
    have harg : -(3 * (0 : ℝ)) = 0 := by norm_num
    rw [harg, Real.exp_zero]
    ring
  · rw [ite_eq_right hx]
    have hfun : (fun y : ℝ => jointPDF36 x y) = fun _ => 0 := by
      funext y
      unfold jointPDF36
      rw [ite_eq_right (by intro h; exact hx h.1)]
    rw [hfun, integral_zero]

private lemma marginalY36_eq (y : ℝ) :
    marginalY36 y = if 0 < y then 3 * Real.exp (-(3 * y)) else 0 := by
  unfold marginalY36
  by_cases hy : 0 < y
  · rw [ite_eq_left hy]
    have hfun : (fun x : ℝ => jointPDF36 x y) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun x : ℝ => 6 * Real.exp (-(3 * y)) * Real.exp (-(2 * x))) := by
      funext x
      unfold jointPDF36
      by_cases hx : 0 < x
      · rw [ite_eq_left ⟨hx, hy⟩, Set.indicator_of_mem (by simpa using hx)]
        have hexp : Real.exp (-(2 * x + 3 * y)) =
            Real.exp (-(3 * y)) * Real.exp (-(2 * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · rw [ite_eq_right (by intro h; exact hx h.1),
          Set.indicator_of_notMem (by simpa using hx)]
    rw [hfun, integral_indicator measurableSet_Ioi]
    rw [show ∫ x in Set.Ioi (0 : ℝ), (6 * Real.exp (-(3 * y)) * Real.exp (-(2 * x))) =
        6 * Real.exp (-(3 * y)) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(2 * x)) by
      rw [integral_const_mul]]
    rw [integral_exp_neg_mul_Ioi (r := 2) (c := 0) (by norm_num)]
    have harg : -(2 * (0 : ℝ)) = 0 := by norm_num
    rw [harg, Real.exp_zero]
    ring
  · rw [ite_eq_right hy]
    have hfun : (fun x : ℝ => jointPDF36 x y) = fun _ => 0 := by
      funext x
      unfold jointPDF36
      rw [ite_eq_right (by intro h; exact hy h.2)]
    rw [hfun, integral_zero]

private lemma jointPDF36_factor (x y : ℝ) :
    jointPDF36 x y = marginalX36 x * marginalY36 y := by
  rw [marginalX36_eq x, marginalY36_eq y]
  unfold jointPDF36
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx, ite_eq_left hy]
    have hexp : Real.exp (-(2 * x + 3 * y)) =
        Real.exp (-(2 * x)) * Real.exp (-(3 * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · rw [ite_eq_right (by intro h; exact hy h.2), ite_eq_left hx, ite_eq_right hy]
    ring
  · rw [ite_eq_right (by intro h; exact hx h.1), ite_eq_right hx, ite_eq_left hy]
    ring
  · rw [ite_eq_right (by intro h; exact hx h.1), ite_eq_right hx, ite_eq_right hy]
    ring

private lemma pair36_indep :
    IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2) pair36 := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 3) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  unfold pair36
  simpa using indepFun_prod (μ := ProbabilityTheory.expMeasure 2)
    (ν := ProbabilityTheory.expMeasure 3) measurable_id measurable_id

private lemma pair36_rect_real :
    pair36.real {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < 3 ∧ 1 < p.2 ∧ p.2 < 2} =
      (Real.exp (-2) - Real.exp (-6)) * (Real.exp (-3) - Real.exp (-6)) := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 3) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hset : {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < 3 ∧ 1 < p.2 ∧ p.2 < 2} =
      Set.Ioo (1 : ℝ) 3 ×ˢ Set.Ioo (1 : ℝ) 2 := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
    tauto
  unfold pair36
  rw [hset, measureReal_prod_prod, expMeasure_Ioo_real (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num),
    expMeasure_Ioo_real (by norm_num : (0 : ℝ) < 3) (by norm_num) (by norm_num)]
  norm_num

theorem p3_6_1 : p3_6_1_stmt := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 3) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hprob : IsProbabilityMeasure pair36 := by
    unfold pair36
    infer_instance
  refine ⟨hprob, ?_, ?_, ?_⟩
  · intro x y
    exact cdf36_eq x y
  · intro c hc
    have hfmt1 : cdfFormula36 1 1 1 =
        (1 - Real.exp (-2)) * (1 - Real.exp (-3)) := by
      unfold cdfFormula36
      simp
    have hfmtc : cdfFormula36 c 1 1 =
        c * ((1 - Real.exp (-2)) * (1 - Real.exp (-3))) := by
      unfold cdfFormula36
      simp
      ring
    have h11 := hc 1 1
    rw [cdf36_eq 1 1, hfmt1, hfmtc] at h11
    have h2 : 1 - Real.exp (-2) ≠ 0 := by
      have hlt : Real.exp (-2) < 1 := by
        rw [Real.exp_lt_one_iff]
        norm_num
      intro h0
      linarith
    have h3 : 1 - Real.exp (-3) ≠ 0 := by
      have hlt : Real.exp (-3) < 1 := by
        rw [Real.exp_lt_one_iff]
        norm_num
      intro h0
      linarith
    have hprod : (1 - Real.exp (-2)) * (1 - Real.exp (-3)) ≠ 0 := mul_ne_zero h2 h3
    have h11' : (1 : ℝ) * ((1 - Real.exp (-2)) * (1 - Real.exp (-3))) =
        c * ((1 - Real.exp (-2)) * (1 - Real.exp (-3))) := by
      rw [one_mul]
      exact h11
    have hone : (1 : ℝ) = c := mul_right_cancel₀ hprod h11'
    exact hone.symm
  · exact jointMeasure36_eq_pair

theorem p3_6_2 : p3_6_2_stmt := by
  refine ⟨marginalX36_eq, marginalY36_eq, jointPDF36_factor, pair36_indep⟩

theorem p3_6_3 : p3_6_3_stmt := pair36_rect_real

theorem p3_6 : p3_6_stmt := ⟨p3_6_1, p3_6_2, p3_6_3⟩

end

end awesome_exams.ma212.midterm.y2025_spring.p3_6
