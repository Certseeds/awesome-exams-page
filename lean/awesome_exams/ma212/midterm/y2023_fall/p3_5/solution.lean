module

public import awesome_exams.ma212.midterm.y2023_fall.p3_5.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_5

open MeasureTheory

@[expose] public section

private lemma region35_measurable : MeasurableSet region35 := by
  unfold region35
  measurability

private lemma integral_linear (a b u v : ℝ) (hab : a ≤ b) :
    ∫ y in Set.Ioo a b, (u * y + v) ∂volume =
      u * (b ^ 2 - a ^ 2) / 2 + v * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h1 : IntervalIntegrable (fun x : ℝ => u * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ => v) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  simp
  ring

private lemma lintegral_Ioo_ofReal_linear (a b u v : ℝ) (hab : a ≤ b)
    (hnonneg : ∀ y ∈ Set.Ioo a b, 0 ≤ u * y + v) :
    ∫⁻ y in Set.Ioo a b, ENNReal.ofReal (u * y + v) ∂volume =
      ENNReal.ofReal (u * (b ^ 2 - a ^ 2) / 2 + v * (b - a)) := by
  have hint : IntegrableOn (fun y : ℝ => u * y + v) (Set.Ioo a b) volume := by
    have hIcc : IntegrableOn (fun y : ℝ => u * y + v) (Set.Icc a b) volume :=
      (continuous_const.mul continuous_id |>.add continuous_const).integrableOn_Icc
    exact hIcc.mono_set Set.Ioo_subset_Icc_self
  have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioo a b)]
      (fun y : ℝ => u * y + v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hnonneg y hy
  have hconv := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioo a b)) (f := fun y : ℝ => u * y + v) hint hnn
  rw [← hconv, integral_linear a b u v hab]

private lemma volume_region35 : (volume : Measure (ℝ × ℝ)) region35 = 1 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply_symm region35_measurable]
  have hsec : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' region35) =
      if 0 < y ∧ y < 1 then ENNReal.ofReal (2 * y) else 0 := by
    intro y
    by_cases hy : 0 < y ∧ y < 1
    · rw [ite_eq_left hy]
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' region35 = Set.Ioo (-y) y := by
        ext x
        constructor
        · intro hx
          have hx' : |x| < y ∧ y < 1 := by simpa [region35] using hx
          exact abs_lt.mp hx'.1
        · intro hx
          have hx' : -y < x ∧ x < y := by simpa [Set.mem_Ioo] using hx
          exact ⟨abs_lt.mpr hx', hy.2⟩
      rw [hpre, Real.volume_Ioo]
      congr 1
      ring
    · rw [ite_eq_right hy]
      have hempty : (fun x : ℝ => (x, y)) ⁻¹' region35 = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' : |x| < y ∧ y < 1 := by simpa [region35] using hx
          by_cases hy0 : 0 < y
          · have hy1 : ¬ y < 1 := fun h => hy ⟨hy0, h⟩
            linarith [hx'.2, hy1]
          · have hy0' : y ≤ 0 := le_of_not_gt hy0
            linarith [hx'.1, hy0', abs_nonneg x]
        · intro hx; exact hx.elim
      rw [hempty, measure_empty]
  simp_rw [hsec]
  have hind : (fun y : ℝ => if 0 < y ∧ y < 1 then ENNReal.ofReal (2 * y) else 0) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun y : ℝ => ENNReal.ofReal (2 * y)) := by
    funext y
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · have hy' : 0 < y ∧ y < 1 := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_mem hy, ite_eq_left hy']
    · have hy' : ¬ (0 < y ∧ y < 1) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_notMem hy, ite_eq_right hy']
  rw [hind, lintegral_indicator measurableSet_Ioo]
  have hlin : ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * y) ∂volume =
      ENNReal.ofReal 1 := by
    have h := lintegral_Ioo_ofReal_linear 0 1 2 0 (by norm_num)
      (fun y hy => by linarith [hy.1])
    simpa using h
  rw [hlin]
  norm_num

private lemma marginalY35_of_pos_lt (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    marginalY35 y = 2 * y := by
  unfold marginalY35
  have hind : (fun x : ℝ => jointDensity35 x y) =
      (Set.Ioo (-y) y).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (-y) y
    · have hx' : -y < x ∧ x < y := by simpa [Set.mem_Ioo] using hx
      rw [Set.indicator_of_mem hx]
      unfold jointDensity35
      rw [ite_eq_left ⟨by rw [abs_lt]; exact hx', hy1⟩]
    · have hx' : ¬ (-y < x ∧ x < y) := by simpa [Set.mem_Ioo] using hx
      rw [Set.indicator_of_notMem hx]
      unfold jointDensity35
      have hnot : ¬ (|x| < y ∧ y < 1) := by
        intro h
        exact hx' (abs_lt.mp h.1)
      rw [ite_eq_right hnot]
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith : (-y : ℝ) ≤ y)]
  simp only [smul_eq_mul, mul_one]
  ring

private lemma marginalY35_of_not_pos_lt (y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) :
    marginalY35 y = 0 := by
  unfold marginalY35
  have hfun : (fun x : ℝ => jointDensity35 x y) = 0 := by
    funext x
    unfold jointDensity35
    have hnot : ¬ (|x| < y ∧ y < 1) := by
      intro h
      rcases hy with hy | hy
      · linarith [h.1, hy, abs_nonneg x]
      · linarith [h.2, hy]
    rw [ite_eq_right hnot]
    simp
  rw [hfun]
  simp

private lemma marginalX35_of_abs_lt (x : ℝ) (hx : |x| < 1) :
    marginalX35 x = 1 - |x| := by
  unfold marginalX35
  have hind : (fun y : ℝ => jointDensity35 x y) =
      (Set.Ioo |x| 1).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext y
    by_cases hy : y ∈ Set.Ioo |x| 1
    · have hy' : |x| < y ∧ y < 1 := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_mem hy]
      unfold jointDensity35
      rw [ite_eq_left hy']
    · have hy' : ¬ (|x| < y ∧ y < 1) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_notMem hy]
      unfold jointDensity35
      have hnot : ¬ (|x| < y ∧ y < 1) := by
        intro h
        exact hy' ⟨h.1, h.2⟩
      rw [ite_eq_right hnot]
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (le_of_lt hx)]
  simp only [smul_eq_mul, mul_one]

private lemma marginalX35_of_one_le_abs (x : ℝ) (hx : 1 ≤ |x|) :
    marginalX35 x = 0 := by
  unfold marginalX35
  have hfun : (fun y : ℝ => jointDensity35 x y) = 0 := by
    funext y
    unfold jointDensity35
    have hnot : ¬ (|x| < y ∧ y < 1) := by
      intro h
      linarith [h.1, h.2, hx]
    rw [ite_eq_right hnot]
    simp
  rw [hfun]
  simp

private lemma measurableSet_stripX :
    MeasurableSet {p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} := by
  measurability

private lemma measurableSet_stripY :
    MeasurableSet {p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} := by
  measurability

private lemma volume_stripX35 :
    (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ region35) = ENNReal.ofReal (1 / 8) := by
  have hmeas : MeasurableSet ({p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ region35) :=
    measurableSet_stripX.inter region35_measurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply_symm hmeas]
  have hsec : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
        ({p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ region35)) =
      if (1 / 2 : ℝ) < y ∧ y < 1 then ENNReal.ofReal (y - 1 / 2) else 0 := by
    intro y
    by_cases hy : (1 / 2 : ℝ) < y ∧ y < 1
    · rw [ite_eq_left hy]
      have hpre : (fun x : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ region35) = Set.Ioo (1 / 2 : ℝ) y := by
        ext x
        constructor
        · intro hx
          have hx' : (1 / 2 : ℝ) < x ∧ |x| < y ∧ y < 1 := by
            simpa [region35] using hx
          have hxlt : x < y := (abs_lt.mp hx'.2.1).2
          exact ⟨hx'.1, hxlt⟩
        · intro hx
          have hx' : (1 / 2 : ℝ) < x ∧ x < y := by simpa [Set.mem_Ioo] using hx
          have hxpos : 0 < x := by linarith
          have habs : |x| < y := by rw [abs_of_pos hxpos]; exact hx'.2
          exact ⟨hx'.1, habs, hy.2⟩
      rw [hpre, Real.volume_Ioo]
    · rw [ite_eq_right hy]
      have hempty : (fun x : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ region35) = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' : (1 / 2 : ℝ) < x ∧ |x| < y ∧ y < 1 := by
            simpa [region35] using hx
          have hxlt : x < y := (abs_lt.mp hx'.2.1).2
          exact hy ⟨by linarith [hx'.1, hxlt], hx'.2.2⟩
        · intro hx; exact hx.elim
      rw [hempty, measure_empty]
  simp_rw [hsec]
  have hind : (fun y : ℝ =>
        if (1 / 2 : ℝ) < y ∧ y < 1 then ENNReal.ofReal (y - 1 / 2) else 0) =
      (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun y : ℝ => ENNReal.ofReal (y - 1 / 2)) := by
    funext y
    by_cases hy : y ∈ Set.Ioo (1 / 2 : ℝ) 1
    · have hy' : (1 / 2 : ℝ) < y ∧ y < 1 := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_mem hy, ite_eq_left hy']
    · have hy' : ¬ ((1 / 2 : ℝ) < y ∧ y < 1) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_notMem hy, ite_eq_right hy']
  rw [hind, lintegral_indicator measurableSet_Ioo]
  have hlin : ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (y - 1 / 2) ∂volume =
      ENNReal.ofReal (1 / 8) := by
    have h := lintegral_Ioo_ofReal_linear (1 / 2) 1 1 (-1 / 2) (by norm_num)
      (fun y hy => by linarith [hy.1])
    have heq : (fun y : ℝ => ENNReal.ofReal (y - 1 / 2)) =
        (fun y : ℝ => ENNReal.ofReal (1 * y + (-1 / 2))) := by
      funext y; congr 1; ring
    rw [heq]
    rw [h]
    congr 1
    norm_num
  rw [hlin]

private lemma volume_stripY35 :
    (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} ∩ region35) = ENNReal.ofReal (1 / 4) := by
  have hmeas : MeasurableSet ({p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} ∩ region35) :=
    measurableSet_stripY.inter region35_measurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply_symm hmeas]
  have hsec : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
        ({p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} ∩ region35)) =
      if 0 < y ∧ y < 1 / 2 then ENNReal.ofReal (2 * y) else 0 := by
    intro y
    by_cases hy : 0 < y ∧ y < 1 / 2
    · rw [ite_eq_left hy]
      have hpre : (fun x : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} ∩ region35) = Set.Ioo (-y) y := by
        ext x
        constructor
        · intro hx
          have hx' : y < 1 / 2 ∧ |x| < y ∧ y < 1 := by
            simpa [region35] using hx
          exact abs_lt.mp hx'.2.1
        · intro hx
          have hx' : -y < x ∧ x < y := by simpa [Set.mem_Ioo] using hx
          refine ⟨hy.2, abs_lt.mpr hx', ?_⟩
          linarith [hy.2]
      rw [hpre, Real.volume_Ioo]
      ring_nf
    · rw [ite_eq_right hy]
      have hempty : (fun x : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} ∩ region35) = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' : y < 1 / 2 ∧ |x| < y ∧ y < 1 := by
            simpa [region35] using hx
          by_cases hy0 : 0 < y
          · have hy1 : ¬ y < 1 / 2 := fun h => hy ⟨hy0, h⟩
            linarith [hx'.1, hy1]
          · have hy0' : y ≤ 0 := le_of_not_gt hy0
            linarith [hx'.2.1, hy0', abs_nonneg x]
        · intro hx; exact hx.elim
      rw [hempty, measure_empty]
  simp_rw [hsec]
  have hind : (fun y : ℝ => if 0 < y ∧ y < 1 / 2 then ENNReal.ofReal (2 * y) else 0) =
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun y : ℝ => ENNReal.ofReal (2 * y)) := by
    funext y
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · have hy' : 0 < y ∧ y < 1 / 2 := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_mem hy, ite_eq_left hy']
    · have hy' : ¬ (0 < y ∧ y < 1 / 2) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_notMem hy, ite_eq_right hy']
  rw [hind, lintegral_indicator measurableSet_Ioo]
  have hlin : ∫⁻ y in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 * y) ∂volume =
      ENNReal.ofReal (1 / 4) := by
    have h := lintegral_Ioo_ofReal_linear 0 (1 / 2) 2 0 (by norm_num)
      (fun y hy => by linarith [hy.1])
    have h2 : (fun y : ℝ => ENNReal.ofReal (2 * y + 0)) =
        (fun y : ℝ => ENNReal.ofReal (2 * y)) := by
      funext y
      congr 1
      ring
    rw [h2] at h
    rw [h]
    congr 1
    norm_num
  rw [hlin]

theorem p3_5_1 : p3_5_1_stmt := by
  have hprob : IsProbabilityMeasure joint35 := by
    constructor
    unfold joint35
    rw [Measure.restrict_apply_univ, volume_region35]
  refine ⟨hprob, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy1
    exact marginalY35_of_pos_lt y hy0 hy1
  · intro y hy
    exact marginalY35_of_not_pos_lt y hy
  · intro x hx
    exact marginalX35_of_abs_lt x hx
  · intro x hx
    exact marginalX35_of_one_le_abs x hx

theorem p3_5_2 : p3_5_2_stmt := by
  let S : Set (ℝ × ℝ) := {p | (1 / 2 : ℝ) < p.1}
  let T : Set (ℝ × ℝ) := {p | p.2 < (1 / 2 : ℝ)}
  have hSmeas : MeasurableSet S := measurableSet_stripX
  have hTmeas : MeasurableSet T := measurableSet_stripY
  have hSval : joint35.real S = 1 / 8 := by
    unfold joint35 S
    rw [measureReal_restrict_apply measurableSet_stripX, measureReal_def, volume_stripX35]
    norm_num
  have hTval : joint35.real T = 1 / 4 := by
    unfold joint35 T
    rw [measureReal_restrict_apply measurableSet_stripY, measureReal_def, volume_stripY35]
    norm_num
  have hSTval : joint35.real (S ∩ T) = 0 := by
    have hempty : (S ∩ T) ∩ region35 = ∅ := by
      ext p
      constructor
      · intro hp
        have hpS : p.1 > (1 / 2 : ℝ) := hp.1.1
        have hpT : p.2 < (1 / 2 : ℝ) := hp.1.2
        have hpR : |p.1| < p.2 ∧ p.2 < 1 := hp.2
        exfalso
        linarith [le_abs_self p.1, hpS, hpT, hpR.1]
      · intro hp; exact hp.elim
    unfold joint35
    rw [measureReal_restrict_apply (hSmeas.inter hTmeas), hempty, measureReal_empty]
  have hnotIndep : ¬ ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1)
      (fun p : ℝ × ℝ => p.2) joint35 := by
    intro hInd
    have hSpre : (fun p : ℝ × ℝ => p.1) ⁻¹' Set.Ioi (1 / 2 : ℝ) = S := by
      ext p; rfl
    have hTpre : (fun p : ℝ × ℝ => p.2) ⁻¹' Set.Iio (1 / 2 : ℝ) = T := by
      ext p; rfl
    have heq := hInd.measure_inter_preimage_eq_mul (Set.Ioi (1 / 2 : ℝ))
      (Set.Iio (1 / 2 : ℝ)) measurableSet_Ioi measurableSet_Iio
    rw [hSpre, hTpre] at heq
    have hR : joint35.real (S ∩ T) = joint35.real S * joint35.real T := by
      have h := congrArg ENNReal.toReal heq
      simpa [measureReal_def, ENNReal.toReal_mul] using h
    rw [hSTval, hSval, hTval] at hR
    norm_num at hR
  refine ⟨hnotIndep, ?_⟩
  refine ⟨0, 1 / 4, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · have hJ : jointDensity35 0 (1 / 4) = 1 := by
      unfold jointDensity35
      norm_num
    have hMX : marginalX35 0 = 1 := by
      have h := marginalX35_of_abs_lt 0 (by norm_num : |(0 : ℝ)| < 1)
      simpa using h
    have hMY : marginalY35 (1 / 4) = 1 / 2 := by
      have h := marginalY35_of_pos_lt (1 / 4) (by norm_num) (by norm_num)
      linarith
    rw [hJ, hMX, hMY]
    norm_num

theorem p3_5_3 : p3_5_3_stmt := by
  intro x y hxy hy1
  have hypos : 0 < y := lt_of_le_of_lt (abs_nonneg x) hxy
  have hx1 : |x| < 1 := lt_trans hxy hy1
  have hJ : jointDensity35 x y = 1 := by
    unfold jointDensity35
    rw [ite_eq_left ⟨hxy, hy1⟩]
  have hMY : marginalY35 y = 2 * y := marginalY35_of_pos_lt y hypos hy1
  have hMX : marginalX35 x = 1 - |x| := marginalX35_of_abs_lt x hx1
  constructor
  · unfold condDensityXY35
    rw [hJ, hMY]
  · unfold condDensityYX35
    rw [hJ, hMX]

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2, p3_5_3⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p3_5
