module

public import awesome_exams.ma212.midterm.y2023_fall.p1_2.statement
import Aesop.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_2

open MeasureTheory

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  constructor
  · rintro ⟨μ, hprob, hF⟩
    haveI : IsProbabilityMeasure μ := hprob
    have h1 : rawF12 1 = 2 / 3 := by norm_num [rawF12]
    have h2 : rawF12 2 = 1 / 3 := by norm_num [rawF12]
    have hF1 := hF 1
    have hF2 := hF 2
    have hsub : Set.Iic (1 : ℝ) ⊆ Set.Iic 2 := Set.Iic_subset_Iic.mpr (by norm_num)
    have hmono := measureReal_mono (μ := μ) hsub
    linarith
  · let f : ℝ → ℝ := fun u => -Real.sqrt (2 * u / (1 - u))
    let μ : Measure ℝ := Measure.map f (volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hprobRestr : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      constructor
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    haveI : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hprobRestr
    have hprobμ : IsProbabilityMeasure μ := inferInstance
    have hf_meas : Measurable f := by
      unfold f
      fun_prop
    have hdom_vol : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    have hf_neg_lt_zero : ∀ u : ℝ, 0 < u → u < 1 → f u < 0 := by
      intro u hu0 hu1
      unfold f
      have hfrac_pos : 0 < 2 * u / (1 - u) := by
        apply div_pos
        · positivity
        · linarith
      have hsqrt_pos : 0 < Real.sqrt (2 * u / (1 - u)) := Real.sqrt_pos.mpr hfrac_pos
      linarith
    have hpre_nonneg : ∀ {x : ℝ}, 0 ≤ x →
        f ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      ext u
      constructor
      · intro hu
        exact hu.2
      · intro hu
        refine ⟨?_, hu⟩
        have hneg := hf_neg_lt_zero u hu.1 hu.2
        exact le_trans hneg.le hx
    have hpre_neg : ∀ {x : ℝ}, x < 0 →
        f ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (x ^ 2 / (2 + x ^ 2)) 1 := by
      intro x hx
      ext u
      constructor
      · intro hu
        have hu0 : 0 < u := hu.2.1
        have hu1 : u < 1 := hu.2.2
        have h1u : 0 < 1 - u := by linarith
        have hfrac_pos : 0 < 2 * u / (1 - u) := by
          apply div_pos
          · positivity
          · linarith
        have hineq : -Real.sqrt (2 * u / (1 - u)) ≤ x := hu.1
        have hs : -x ≤ Real.sqrt (2 * u / (1 - u)) := by linarith
        have hsq : (-x) ^ 2 ≤ 2 * u / (1 - u) := by
          have := (Real.le_sqrt (by linarith : 0 ≤ -x) hfrac_pos.le).mp hs
          simpa [neg_sq] using this
        have hcross : (-x) ^ 2 * (1 - u) ≤ 2 * u := by
          have := (le_div_iff₀ h1u).mp hsq
          linarith
        have hden : 0 < 2 + x ^ 2 := by positivity
        have hc_le : x ^ 2 / (2 + x ^ 2) ≤ u := by
          rw [div_le_iff₀ hden]
          nlinarith
        refine ⟨hc_le, hu1⟩
      · intro hu
        have hu0 : 0 < u := by
          have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (ne_of_lt hx)
          have hc : 0 < x ^ 2 / (2 + x ^ 2) := div_pos hx2 (by positivity)
          linarith [hu.1]
        have hu1 : u < 1 := hu.2
        refine ⟨?_, ⟨hu0, hu1⟩⟩
        have h1u : 0 < 1 - u := by linarith
        have hden : 0 < 2 + x ^ 2 := by positivity
        have hc_le : x ^ 2 / (2 + x ^ 2) ≤ u := hu.1
        have hmul : x ^ 2 ≤ u * (2 + x ^ 2) := by
          have := (div_le_iff₀ hden).mp hc_le
          nlinarith
        have hcross : (-x) ^ 2 * (1 - u) ≤ 2 * u := by
          nlinarith
        have hsq : (-x) ^ 2 ≤ 2 * u / (1 - u) := by
          rw [le_div_iff₀ h1u]
          linarith
        have hs : -x ≤ Real.sqrt (2 * u / (1 - u)) := by
          have hfrac_nonneg : 0 ≤ 2 * u / (1 - u) := by positivity
          have := (Real.le_sqrt (by linarith : 0 ≤ -x) hfrac_nonneg).mpr (by simpa [neg_sq] using hsq)
          exact this
        change -Real.sqrt (2 * u / (1 - u)) ≤ x
        linarith
    have hF : ∀ x : ℝ, F12 x = μ.real (Set.Iic x) := by
      intro x
      unfold F12
      have hmap : μ.real (Set.Iic x) =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (f ⁻¹' Set.Iic x) := by
        exact map_measureReal_apply hf_meas measurableSet_Iic
      by_cases hx : x ≤ 0
      · rw [ite_eq_left hx]
        unfold rawF12
        by_cases hx0 : x = 0
        · subst hx0
          have hpre : f ⁻¹' Set.Iic (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 =
              Set.Ioo (0 : ℝ) 1 := hpre_nonneg le_rfl
          rw [hmap, measureReal_restrict_apply (hf_meas measurableSet_Iic),
            hpre, hdom_vol]
          norm_num
        · have hxlt : x < 0 := lt_of_le_of_ne hx hx0
          have hpre := hpre_neg hxlt
          rw [hmap, measureReal_restrict_apply (hf_meas measurableSet_Iic), hpre]
          rw [Real.volume_real_Ico_of_le (by
            have hden : 0 < 2 + x ^ 2 := by positivity
            rw [div_le_iff₀ hden]
            nlinarith)]
          have hden : 0 < 2 + x ^ 2 := by positivity
          field_simp [hden.ne']
          ring
      · rw [ite_eq_right hx]
        have hxpos : 0 ≤ x := le_of_not_ge hx
        have hpre := hpre_nonneg hxpos
        rw [hmap, measureReal_restrict_apply (hf_meas measurableSet_Iic), hpre, hdom_vol]
    have hIoi0 : μ.real (Set.Ioi (0 : ℝ)) = 0 := by
      have hmap : μ.real (Set.Ioi (0 : ℝ)) =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (f ⁻¹' Set.Ioi (0 : ℝ)) := by
        exact map_measureReal_apply hf_meas measurableSet_Ioi
      rw [hmap, measureReal_restrict_apply (hf_meas measurableSet_Ioi)]
      have hempty : f ⁻¹' Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u
        constructor
        · intro hu
          have hneg := hf_neg_lt_zero u hu.2.1 hu.2.2
          exact (not_lt_of_ge hneg.le) hu.1
        · intro hu
          exact hu.elim
      rw [hempty, measureReal_empty]
    have hIio0 : μ.real (Set.Iio (0 : ℝ)) = 1 := by
      have hmap : μ.real (Set.Iio (0 : ℝ)) =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (f ⁻¹' Set.Iio (0 : ℝ)) := by
        exact map_measureReal_apply hf_meas measurableSet_Iio
      rw [hmap, measureReal_restrict_apply (hf_meas measurableSet_Iio)]
      have hpre : f ⁻¹' Set.Iio (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u
        constructor
        · intro hu
          exact hu.2
        · intro hu
          exact ⟨hf_neg_lt_zero u hu.1 hu.2, hu⟩
      rw [hpre, hdom_vol]
    have hpos : ∀ x : ℝ, x < 0 → 0 < μ.real (Set.Iic x) := by
      intro x hx
      rw [← hF x]
      unfold F12 rawF12
      rw [ite_eq_left hx.le]
      positivity
    exact ⟨μ, hprobμ, hF, hIoi0, hIio0, hpos⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p1_2
