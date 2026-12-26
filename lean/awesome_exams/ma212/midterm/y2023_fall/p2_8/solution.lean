module

public import awesome_exams.ma212.midterm.y2023_fall.p2_8.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_8

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma measurable_joint28 :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity28 p)) := by
  unfold jointDensity28
  apply Measurable.ennreal_ofReal
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1} := by
    measurability
  refine Measurable.ite hset ?_ measurable_const
  exact Measurable.div measurable_const measurable_fst

private lemma inner28_univ (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (jointDensity28 (x, y)) ∂volume =
      if 0 < x ∧ x < 1 then 1 else 0 := by
  by_cases hx : 0 < x ∧ x < 1
  · rw [ite_eq_left hx]
    have hfun : (fun y : ℝ => ENNReal.ofReal (jointDensity28 (x, y))) =
        (Set.Ioo (0 : ℝ) x).indicator (fun _ : ℝ => ENNReal.ofReal (1 / x)) := by
      funext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) x
      · have hy' : 0 < y ∧ y < x := by simpa [Set.mem_Ioo] using hy
        rw [Set.indicator_of_mem hy]
        unfold jointDensity28
        dsimp only
        rw [ite_eq_left ⟨hx.1, hx.2, hy'.1, hy'.2⟩]
      · have hy' : ¬ (0 < y ∧ y < x) := by simpa [Set.mem_Ioo] using hy
        rw [Set.indicator_of_notMem hy]
        unfold jointDensity28
        dsimp only
        rw [ite_eq_right]
        · simp
        · intro h
          exact hy' ⟨h.2.2.1, h.2.2.2⟩
    rw [hfun, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
      Real.volume_Ioo]
    have hcalc : (1 / x) * (x - 0) = 1 := by
      field_simp [hx.1.ne']
      ring
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hx.1.le), hcalc,
      ENNReal.ofReal_one]
  · rw [ite_eq_right hx]
    have hfun : (fun y : ℝ => ENNReal.ofReal (jointDensity28 (x, y))) = 0 := by
      funext y
      unfold jointDensity28
      dsimp only
      rw [ite_eq_right]
      · simp
      · intro h
        exact hx ⟨h.1, h.2.1⟩
    rw [hfun]
    exact lintegral_zero

private lemma inner28_Ici (x : ℝ) :
    ∫⁻ y in Set.Ici (1 / 3 : ℝ), ENNReal.ofReal (jointDensity28 (x, y)) ∂volume =
      if 1 / 3 < x ∧ x < 1 then ENNReal.ofReal (1 - 1 / (3 * x)) else 0 := by
  by_cases hx : 1 / 3 < x ∧ x < 1
  · rw [ite_eq_left hx]
    have hcongr : ∀ y ∈ Set.Ici (1 / 3 : ℝ),
        ENNReal.ofReal (jointDensity28 (x, y)) =
        (Set.Ico (1 / 3 : ℝ) x).indicator (fun _ : ℝ => ENNReal.ofReal (1 / x)) y := by
      intro y hy
      have hy' : (1 / 3 : ℝ) ≤ y := by simpa using hy
      have hy0 : 0 < y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hy'
      by_cases hyx : y < x
      · have hmem : y ∈ Set.Ico (1 / 3 : ℝ) x := ⟨hy', hyx⟩
        rw [Set.indicator_of_mem hmem]
        unfold jointDensity28
        dsimp only
        rw [ite_eq_left ⟨by linarith [hx.1], hx.2, hy0, hyx⟩]
      · have hnot : y ∉ Set.Ico (1 / 3 : ℝ) x := fun h => hyx h.2
        rw [Set.indicator_of_notMem hnot]
        unfold jointDensity28
        dsimp only
        rw [ite_eq_right]
        · simp
        · intro h
          exact hyx h.2.2.2
    rw [setLIntegral_congr_fun measurableSet_Ici hcongr]
    rw [setLIntegral_indicator measurableSet_Ico (fun _ : ℝ => ENNReal.ofReal (1 / x))]
    have hinter : Set.Ico (1 / 3 : ℝ) x ∩ Set.Ici (1 / 3 : ℝ) = Set.Ico (1 / 3 : ℝ) x :=
      Set.inter_eq_left.mpr (fun y hy => hy.1)
    rw [hinter, setLIntegral_const, Real.volume_Ico]
    have hcalc : (1 / x) * (x - 1 / 3) = 1 - 1 / (3 * x) := by
      have hxpos : 0 < x := by linarith [hx.1]
      field_simp [hxpos.ne']
    have hxpos : 0 < x := by linarith [hx.1]
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hxpos.le), hcalc]
  · rw [ite_eq_right hx]
    have hzero : ∀ y ∈ Set.Ici (1 / 3 : ℝ),
        ENNReal.ofReal (jointDensity28 (x, y)) = 0 := by
      intro y hy
      have hy' : (1 / 3 : ℝ) ≤ y := by simpa using hy
      unfold jointDensity28
      dsimp only
      rw [ite_eq_right]
      · simp
      · intro h
        exact hx ⟨by linarith [hy', h.2.2.2], h.2.1⟩
    rw [setLIntegral_congr_fun measurableSet_Ici hzero]
    simp

private lemma continuousOn_lin (b : ℝ) :
    ContinuousOn (fun x : ℝ => 1 - 1 / (3 * x)) (Set.Icc (1 / 3 : ℝ) b) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hx.1
  refine (continuousAt_const.sub ?_).continuousWithinAt
  refine ContinuousAt.div continuousAt_const ?_ ?_
  · exact continuousAt_const.mul continuousAt_id
  · exact (mul_pos (by norm_num : (0 : ℝ) < 3) hxpos).ne'

private lemma integral_lin (b : ℝ) (hb : (1 / 3 : ℝ) ≤ b) :
    ∫ x in Set.Ioo (1 / 3 : ℝ) b, (1 - 1 / (3 * x)) ∂volume =
      (b - 1 / 3) - (1 / 3) * Real.log (b / (1 / 3)) := by
  let F : ℝ → ℝ := fun x => x - (1 / 3) * Real.log x
  let f : ℝ → ℝ := fun x => 1 - 1 / (3 * x)
  have ha : (0 : ℝ) < 1 / 3 := by norm_num
  have hcontF : ContinuousOn F (Set.Icc (1 / 3 : ℝ) b) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hlogcont : ContinuousAt Real.log x := Real.continuousAt_log hxpos.ne'
    exact (continuousAt_id.sub (hlogcont.const_mul _)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) b, HasDerivAt F (f x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1.le
    have h' : HasDerivAt (fun y : ℝ => y - (1 / 3) * Real.log y)
        (1 - (1 / 3) * x⁻¹) x :=
      (hasDerivAt_id x).sub ((Real.hasDerivAt_log hxpos.ne').const_mul (1 / 3 : ℝ))
    have hfval : 1 - 1 / (3 * x) = 1 - (1 / 3) * x⁻¹ := by
      field_simp [hxpos.ne']
    have hF : F = fun y : ℝ => y - (1 / 3) * Real.log y := rfl
    rw [hF]
    dsimp only [f]
    rw [hfval]
    exact h'
  have hint : IntervalIntegrable f volume (1 / 3 : ℝ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_lin b)
  have hstep : ∫ x in Set.Ioo (1 / 3 : ℝ) b, f x ∂volume = F b - F (1 / 3) := by
    rw [← integral_Ioc_eq_integral_Ioo (f := f) (x := (1 / 3 : ℝ)) (y := b),
      ← intervalIntegral.integral_of_le hb]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcontF hderiv hint
  rw [show (fun x : ℝ => 1 - 1 / (3 * x)) = f from rfl, hstep]
  dsimp only [F]
  have hbpos : 0 < b := lt_of_lt_of_le ha hb
  rw [Real.log_div hbpos.ne' (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  ring

private lemma lintegral_Ioo_ofReal (b : ℝ) (hb : (1 / 3 : ℝ) ≤ b) :
    ∫⁻ x in Set.Ioo (1 / 3 : ℝ) b, ENNReal.ofReal (1 - 1 / (3 * x)) ∂volume =
      ENNReal.ofReal ((b - 1 / 3) - (1 / 3) * Real.log (b / (1 / 3))) := by
  have hint : IntegrableOn (fun x : ℝ => 1 - 1 / (3 * x))
      (Set.Ioo (1 / 3 : ℝ) b) volume :=
    (ContinuousOn.integrableOn_compact isCompact_Icc
      (continuousOn_lin b)).mono_set Set.Ioo_subset_Icc_self
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioo (1 / 3 : ℝ) b)),
      0 ≤ (fun x : ℝ => 1 - 1 / (3 * x)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxpos : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hx.1
    have hle : 1 / (3 * x) ≤ 1 := by
      have h3x : 0 < 3 * x := mul_pos (by norm_num : (0 : ℝ) < 3) hxpos
      rw [div_le_one₀ h3x]
      nlinarith [hx.1]
    linarith
  have hconv := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioo (1 / 3 : ℝ) b))
    (f := fun x : ℝ => 1 - 1 / (3 * x)) hint hnonneg
  rw [← hconv, integral_lin b hb]

theorem p2_8 : p2_8_stmt := by
  have huniv : jointMeasure28 Set.univ = 1 := by
    unfold jointMeasure28
    rw [withDensity_apply _ MeasurableSet.univ]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [setLIntegral_univ]
    rw [lintegral_prod _ measurable_joint28.aemeasurable]
    simp_rw [inner28_univ]
    have hind : (fun x : ℝ => if 0 < x ∧ x < 1 then (1 : ℝ≥0∞) else 0) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · have hx' : 0 < x ∧ x < 1 := by simpa [Set.mem_Ioo] using hx
        rw [Set.indicator_of_mem hx, ite_eq_left hx']
      · have hx' : ¬ (0 < x ∧ x < 1) := by simpa [Set.mem_Ioo] using hx
        rw [Set.indicator_of_notMem hx, ite_eq_right hx']
    rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
    norm_num
  haveI hprob : IsProbabilityMeasure jointMeasure28 := by
    constructor
    exact huniv
  have hAeq : eventA28 = (Set.univ : Set ℝ) ×ˢ Set.Ici (1 / 3 : ℝ) := by
    ext p; simp [eventA28]
  have hABeq : eventA28 ∩ eventB28 =
      Set.Iic (2 / 3 : ℝ) ×ˢ Set.Ici (1 / 3 : ℝ) := by
    ext p
    simp [eventA28, eventB28, and_comm]
  have hlinA : jointMeasure28 eventA28 =
      ENNReal.ofReal ((2 - Real.log 3) / 3) := by
    unfold jointMeasure28
    rw [withDensity_apply _ (by rw [hAeq]; exact MeasurableSet.univ.prod measurableSet_Ici),
      hAeq]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [setLIntegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity28 p))
      (s := (Set.univ : Set ℝ)) (t := Set.Ici (1 / 3 : ℝ))
      (measurable_joint28.aemeasurable.mono_measure Measure.restrict_le_self)]
    simp_rw [inner28_Ici]
    rw [setLIntegral_univ]
    have hind : (fun x : ℝ =>
        if 1 / 3 < x ∧ x < 1 then ENNReal.ofReal (1 - 1 / (3 * x)) else 0) =
        (Set.Ioo (1 / 3 : ℝ) 1).indicator
          (fun x : ℝ => ENNReal.ofReal (1 - 1 / (3 * x))) := by
      funext x
      by_cases hx : x ∈ Set.Ioo (1 / 3 : ℝ) 1
      · have hx' : 1 / 3 < x ∧ x < 1 := by simpa [Set.mem_Ioo] using hx
        rw [Set.indicator_of_mem hx, ite_eq_left hx']
      · have hx' : ¬ (1 / 3 < x ∧ x < 1) := by simpa [Set.mem_Ioo] using hx
        rw [Set.indicator_of_notMem hx, ite_eq_right hx']
    rw [hind, lintegral_indicator measurableSet_Ioo,
      lintegral_Ioo_ofReal 1 (by norm_num)]
    congr 1
    have hdiv : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [hdiv]
    ring
  have hlinAB : jointMeasure28 (eventA28 ∩ eventB28) =
      ENNReal.ofReal ((1 - Real.log 2) / 3) := by
    unfold jointMeasure28
    rw [withDensity_apply _ (by rw [hABeq]; exact measurableSet_Iic.prod measurableSet_Ici),
      hABeq]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [setLIntegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity28 p))
      (s := Set.Iic (2 / 3 : ℝ)) (t := Set.Ici (1 / 3 : ℝ))
      (measurable_joint28.aemeasurable.mono_measure Measure.restrict_le_self)]
    simp_rw [inner28_Ici]
    have hcongr : ∀ x ∈ Set.Iic (2 / 3 : ℝ),
        (if 1 / 3 < x ∧ x < 1 then ENNReal.ofReal (1 - 1 / (3 * x)) else 0) =
        (Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ)).indicator
          (fun x : ℝ => ENNReal.ofReal (1 - 1 / (3 * x))) x := by
      intro x hx
      have hxle : x ≤ 2 / 3 := hx
      by_cases hxgt : 1 / 3 < x
      · have hmem : x ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ) := ⟨hxgt, hxle⟩
        have hlt1 : x < 1 := by linarith
        rw [Set.indicator_of_mem hmem, ite_eq_left ⟨hxgt, hlt1⟩]
      · have hnot : x ∉ Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ) := fun h => hxgt h.1
        rw [Set.indicator_of_notMem hnot, ite_eq_right]
        intro h
        exact hxgt h.1
    rw [setLIntegral_congr_fun measurableSet_Iic hcongr]
    rw [setLIntegral_indicator measurableSet_Ioc
      (fun x : ℝ => ENNReal.ofReal (1 - 1 / (3 * x)))]
    have hinter : Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ) ∩ Set.Iic (2 / 3 : ℝ) =
        Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ) := by
      apply Set.inter_eq_left.mpr
      intro x hx
      exact hx.2
    rw [hinter]
    have hae : Set.Ioc (1 / 3 : ℝ) (2 / 3 : ℝ) =ᵐ[volume]
        Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) :=
      (Ioo_ae_eq_Ioc (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ))).symm
    rw [setLIntegral_congr hae, lintegral_Ioo_ofReal (2 / 3) (by norm_num)]
    congr 1
    have hdiv : (2 / 3 : ℝ) / (1 / 3) = 2 := by norm_num
    rw [hdiv]
    ring
  have hA_ne : jointMeasure28.real eventA28 ≠ 0 := by
    have hpos : 0 ≤ (2 - Real.log 3) / 3 := by
      have h3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        linarith
      linarith
    rw [measureReal_def, hlinA, ENNReal.toReal_ofReal hpos]
    have h3 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    nlinarith
  have hratio : jointMeasure28.real (eventA28 ∩ eventB28) /
      jointMeasure28.real eventA28 = (1 - Real.log 2) / (2 - Real.log 3) := by
    have hAnonneg : 0 ≤ (2 - Real.log 3) / 3 := by
      have h3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        linarith
      linarith
    have hABnonneg : 0 ≤ (1 - Real.log 2) / 3 := by
      have h2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      linarith
    rw [measureReal_def, measureReal_def, hlinA, hlinAB,
      ENNReal.toReal_ofReal hABnonneg, ENNReal.toReal_ofReal hAnonneg]
    field_simp
  refine ⟨hprob, hA_ne, ?_⟩
  unfold condProb28
  exact hratio

end

end awesome_exams.ma212.midterm.y2023_fall.p2_8
