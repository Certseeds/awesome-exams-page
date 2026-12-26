module

public import awesome_exams.ma212.midterm.y2023_fall.p3_6.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_6

open MeasureTheory
open scoped ENNReal

@[expose] public section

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
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ u * x + v) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (u * x + v) ∂volume =
      ENNReal.ofReal (u * (b ^ 2 - a ^ 2) / 2 + v * (b - a)) := by
  have hint : IntegrableOn (fun x : ℝ => u * x + v) (Set.Ioo a b) volume := by
    have hIcc : IntegrableOn (fun x : ℝ => u * x + v) (Set.Icc a b) volume :=
      (continuous_const.mul continuous_id |>.add continuous_const).integrableOn_Icc
    exact hIcc.mono_set Set.Ioo_subset_Icc_self
  have hnn : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioo a b)]
      (fun x : ℝ => u * x + v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hnonneg x hx
  have hconv := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioo a b)) (f := fun x : ℝ => u * x + v) hint hnn
  rw [← hconv, integral_linear a b u v hab]

private lemma lintegral_Icc_ofReal_linear (a b u v : ℝ) (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ u * x + v) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal (u * x + v) ∂volume =
      ENNReal.ofReal (u * (b ^ 2 - a ^ 2) / 2 + v * (b - a)) := by
  rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := a) (b := b)).symm]
  exact lintegral_Ioo_ofReal_linear a b u v hab hnonneg

private lemma lintegral_Ioc_ofReal_linear (a b u v : ℝ) (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ u * x + v) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (u * x + v) ∂volume =
      ENNReal.ofReal (u * (b ^ 2 - a ^ 2) / 2 + v * (b - a)) := by
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := a) (b := b)).symm]
  exact lintegral_Ioo_ofReal_linear a b u v hab hnonneg

private lemma rect36_measurable : MeasurableSet rect36 := by
  unfold rect36
  exact measurableSet_Icc.prod measurableSet_Icc

private lemma mem_rect36_iff (x y : ℝ) :
    (x, y) ∈ rect36 ↔ (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) := by
  unfold rect36
  simp [Set.mem_Icc]
  tauto

private lemma volume_rect36 : (volume : Measure (ℝ × ℝ)) rect36 = ENNReal.ofReal 2 := by
  unfold rect36
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

private lemma uniform36_prob : IsProbabilityMeasure uniform36 := by
  constructor
  unfold uniform36
  rw [smul_apply, Measure.restrict_apply_univ, volume_rect36]
  change ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 = 1
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma uniform36_real_apply (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    uniform36.real s = (1 / 2 : ℝ) * (volume : Measure (ℝ × ℝ)).real (s ∩ rect36) := by
  unfold uniform36
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply hs]
  norm_num

private def D36 (z : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ≤ z} ∩ rect36

private lemma measurableSet_D36 (z : ℝ) : MeasurableSet (D36 z) := by
  unfold D36 rect36
  measurability

private lemma volume_D36 (z : ℝ) :
    (volume : Measure (ℝ × ℝ)) (D36 z) =
      if z < 0 then 0
      else if z ≤ 1 then ENNReal.ofReal (z ^ 2 / 2)
      else if z ≤ 2 then ENNReal.ofReal (z - 1 / 2)
      else if z ≤ 3 then ENNReal.ofReal (3 * z - z ^ 2 / 2 - 5 / 2)
      else ENNReal.ofReal 2 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply (measurableSet_D36 z)]
  have hsec : ∀ x : ℝ, volume ((fun y : ℝ => (x, y)) ⁻¹' D36 z) =
      if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0 := by
    intro x
    by_cases hx : 0 ≤ x ∧ x ≤ 1
    · rw [ite_eq_left hx]
      have hpre : (fun y : ℝ => (x, y)) ⁻¹' D36 z = Set.Icc (0 : ℝ) (min 2 (z - x)) := by
        ext y
        constructor
        · intro hy
          have hsum : x + y ≤ z := by simpa [D36] using hy.1
          have hrect : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) :=
            (mem_rect36_iff x y).mp hy.2
          refine ⟨hrect.2.1, ?_⟩
          rw [le_min_iff]
          exact ⟨hrect.2.2, by linarith⟩
        · intro hy
          have hy' : 0 ≤ y ∧ y ≤ min 2 (z - x) := by simpa [Set.mem_Icc] using hy
          rw [le_min_iff] at hy'
          refine ⟨?_, ?_⟩
          · change x + y ≤ z
            linarith [hy'.2.2]
          · change (x, y) ∈ rect36
            exact (mem_rect36_iff x y).mpr ⟨hx, ⟨hy'.1, hy'.2.1⟩⟩
      rw [hpre, Real.volume_Icc]
      simp
    · rw [ite_eq_right hx]
      have hempty : (fun y : ℝ => (x, y)) ⁻¹' D36 z = ∅ := by
        ext y
        constructor
        · intro hy
          have hrect : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) :=
            (mem_rect36_iff x y).mp hy.2
          exact hx hrect.1
        · intro hy; exact hy.elim
      rw [hempty, measure_empty]
  simp_rw [hsec]
  by_cases hz0 : z < 0
  · rw [ite_eq_left hz0]
    have hzero : (fun x : ℝ =>
        if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0) = 0 := by
      funext x
      change (if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else (0 : ℝ≥0∞)) = 0
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · rw [ite_eq_left hx, ENNReal.ofReal_eq_zero]
        have hmin : min 2 (z - x) ≤ z - x := min_le_right _ _
        linarith [hz0, hx.1]
      · rw [ite_eq_right hx]
    rw [hzero]
    exact lintegral_zero
  · rw [ite_eq_right hz0]
    have hz0le : 0 ≤ z := le_of_not_gt hz0
    by_cases hz1 : z ≤ 1
    · rw [ite_eq_left hz1]
      have hfun : (fun x : ℝ =>
          if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0) =
          (Set.Icc (0 : ℝ) z).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + z)) := by
        funext x
        by_cases hxm : x ∈ Set.Icc (0 : ℝ) z
        · have hx' : 0 ≤ x ∧ x ≤ z := by simpa [Set.mem_Icc] using hxm
          have hcond : 0 ≤ x ∧ x ≤ 1 := ⟨hx'.1, le_trans hx'.2 hz1⟩
          rw [Set.indicator_of_mem hxm, ite_eq_left hcond]
          have hmin : min 2 (z - x) = z - x := min_eq_right (by linarith [hx'.2, hz1])
          rw [hmin]
          congr 1
          ring
        · have hxm' : ¬ (0 ≤ x ∧ x ≤ z) := by simpa [Set.mem_Icc] using hxm
          rw [Set.indicator_of_notMem hxm]
          by_cases hcond : 0 ≤ x ∧ x ≤ 1
          · rw [ite_eq_left hcond, ENNReal.ofReal_eq_zero]
            have hzlt : z < x := by
              by_contra hle
              exact hxm' ⟨hcond.1, le_of_not_gt hle⟩
            have hmin : min 2 (z - x) ≤ z - x := min_le_right _ _
            linarith
          · rw [ite_eq_right hcond]
      rw [hfun, lintegral_indicator measurableSet_Icc,
        lintegral_Icc_ofReal_linear 0 z (-1) z hz0le (fun x hx => by linarith [hx.2])]
      congr 1
      ring
    · rw [ite_eq_right hz1]
      have hz1lt : 1 < z := lt_of_not_ge hz1
      by_cases hz2 : z ≤ 2
      · rw [ite_eq_left hz2]
        have hfun : (fun x : ℝ =>
            if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0) =
            (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + z)) := by
          funext x
          by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · have hx' : 0 ≤ x ∧ x ≤ 1 := by simpa [Set.mem_Icc] using hx
            rw [Set.indicator_of_mem hx, ite_eq_left hx']
            have hmin : min 2 (z - x) = z - x := min_eq_right (by linarith [hx'.1, hz2])
            rw [hmin]
            congr 1
            ring
          · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
            rw [Set.indicator_of_notMem hx, ite_eq_right hx']
        rw [hfun, lintegral_indicator measurableSet_Icc,
          lintegral_Icc_ofReal_linear 0 1 (-1) z (by norm_num)
            (fun x hx => by linarith [hx.2, hz1lt])]
        congr 1
        ring
      · rw [ite_eq_right hz2]
        have hz2lt : 2 < z := lt_of_not_ge hz2
        by_cases hz3 : z ≤ 3
        · rw [ite_eq_left hz3]
          let a : ℝ := z - 2
          have ha0 : 0 ≤ a := by dsimp [a]; linarith
          have ha1 : a ≤ 1 := by dsimp [a]; linarith
          have hfun : (fun x : ℝ =>
              if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0) =
              (Set.Icc (0 : ℝ) a).indicator (fun _ : ℝ => ENNReal.ofReal 2) +
              (Set.Ioc (a : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + z)) := by
            funext x
            by_cases hA : x ∈ Set.Icc (0 : ℝ) a
            · have hx' : 0 ≤ x ∧ x ≤ a := by simpa [Set.mem_Icc] using hA
              have hcond1 : 0 ≤ x ∧ x ≤ 1 := ⟨hx'.1, le_trans hx'.2 ha1⟩
              have hnotB : x ∉ Set.Ioc (a : ℝ) 1 := by
                intro hB
                have := hB.1
                linarith [hx'.2]
              simp only [Pi.add_apply]
              rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hnotB, add_zero]
              rw [ite_eq_left hcond1]
              have hxa : x ≤ z - 2 := by simpa [a] using hx'.2
              have hmin : min 2 (z - x) = 2 := min_eq_left (by linarith [hxa])
              rw [hmin]
            · by_cases hB : x ∈ Set.Ioc (a : ℝ) 1
              · have hx' : a < x ∧ x ≤ 1 := by simpa [Set.mem_Ioc] using hB
                have hax : z - 2 < x := by simpa [a] using hx'.1
                have hz2pos : 0 < z - 2 := by linarith [hz2lt]
                have hxpos : 0 < x := lt_of_lt_of_le hz2pos hax.le
                have hcond1 : 0 ≤ x ∧ x ≤ 1 := ⟨hxpos.le, hx'.2⟩
                simp only [Pi.add_apply]
                rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB, zero_add]
                rw [ite_eq_left hcond1]
                have hmin : min 2 (z - x) = z - x :=
                  min_eq_right (by linarith [hax])
                rw [hmin]
                congr 1
                ring
              · have hnotcond : ¬ (0 ≤ x ∧ x ≤ 1) := by
                  intro hc
                  by_cases hle : x ≤ a
                  · exact hA ⟨hc.1, hle⟩
                  · exact hB ⟨lt_of_not_ge hle, hc.2⟩
                simp only [Pi.add_apply]
                rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB,
                  zero_add, ite_eq_right hnotcond]
          have hsumfun : ((Set.Icc (0 : ℝ) a).indicator (fun _ : ℝ => ENNReal.ofReal 2) +
              (Set.Ioc (a : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + z))) =
              (fun x : ℝ => (Set.Icc (0 : ℝ) a).indicator (fun _ : ℝ => ENNReal.ofReal 2) x +
                (Set.Ioc (a : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + z)) x) := by
            funext x
            rfl
          rw [hfun, hsumfun, lintegral_add_left
            (measurable_const.indicator measurableSet_Icc)]
          rw [lintegral_indicator measurableSet_Icc,
            lintegral_indicator measurableSet_Ioc]
          have hconstfun : (fun _ : ℝ => ENNReal.ofReal 2) =
              (fun x : ℝ => ENNReal.ofReal (0 * x + 2)) := by
            funext x
            norm_num
          rw [hconstfun]
          rw [lintegral_Icc_ofReal_linear 0 a 0 2 ha0 (fun x hx => by norm_num),
            lintegral_Ioc_ofReal_linear a 1 (-1) z ha1
              (fun x hx => by linarith [hx.2, hz2lt])]
          have ht1 : 0 ≤ 0 * (a ^ 2 - 0 ^ 2) / 2 + 2 * (a - 0) := by
            have ha0' : 0 ≤ a := ha0
            nlinarith
          have ht2 : 0 ≤ -1 * (1 ^ 2 - a ^ 2) / 2 + z * (1 - a) := by
            have hmul : 0 ≤ (3 - z) * (z + 1) :=
              mul_nonneg (by linarith) (by linarith)
            have ha_val : a = z - 2 := rfl
            rw [ha_val]
            nlinarith [hmul]
          rw [← ENNReal.ofReal_add ht1 ht2]
          congr 1
          dsimp [a]
          ring
        · rw [ite_eq_right hz3]
          have hz3lt : 3 < z := lt_of_not_ge hz3
          have hfun : (fun x : ℝ =>
              if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (min 2 (z - x)) else 0) =
              (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ => ENNReal.ofReal 2) := by
            funext x
            by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
            · have hx' : 0 ≤ x ∧ x ≤ 1 := by simpa [Set.mem_Icc] using hx
              rw [Set.indicator_of_mem hx, ite_eq_left hx']
              have hmin : min 2 (z - x) = 2 := min_eq_left (by linarith [hx'.2, hz3lt])
              rw [hmin]
            · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
              rw [Set.indicator_of_notMem hx, ite_eq_right hx']
          rw [hfun, lintegral_indicator measurableSet_Icc]
          have hconstfun : (fun _ : ℝ => ENNReal.ofReal 2) =
              (fun x : ℝ => ENNReal.ofReal (0 * x + 2)) := by
            funext x
            norm_num
          rw [hconstfun]
          rw [lintegral_Icc_ofReal_linear 0 1 0 2 (by norm_num) (fun x hx => by norm_num)]
          norm_num

private lemma volumeReal_D36 (z : ℝ) :
    (volume : Measure (ℝ × ℝ)).real (D36 z) =
      if z < 0 then 0
      else if z ≤ 1 then z ^ 2 / 2
      else if z ≤ 2 then z - 1 / 2
      else if z ≤ 3 then 3 * z - z ^ 2 / 2 - 5 / 2
      else 2 := by
  rw [measureReal_def, volume_D36 z]
  by_cases hz0 : z < 0
  · rw [ite_eq_left hz0, ite_eq_left hz0]
    simp
  · rw [ite_eq_right hz0, ite_eq_right hz0]
    by_cases hz1 : z ≤ 1
    · rw [ite_eq_left hz1, ite_eq_left hz1, ENNReal.toReal_ofReal (by positivity)]
    · rw [ite_eq_right hz1, ite_eq_right hz1]
      have hz1lt : 1 < z := lt_of_not_ge hz1
      by_cases hz2 : z ≤ 2
      · rw [ite_eq_left hz2, ite_eq_left hz2,
          ENNReal.toReal_ofReal (by linarith)]
      · rw [ite_eq_right hz2, ite_eq_right hz2]
        have hz2lt : 2 < z := lt_of_not_ge hz2
        by_cases hz3 : z ≤ 3
        · rw [ite_eq_left hz3, ite_eq_left hz3,
            ENNReal.toReal_ofReal]
          have hmul : 0 ≤ (z - 1) * (5 - z) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [hmul]
        · rw [ite_eq_right hz3, ite_eq_right hz3, ENNReal.toReal_ofReal (by norm_num)]

private lemma volume_leq36 :
    (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ rect36) = ENNReal.ofReal (3 / 2) := by
  have hmeas : MeasurableSet ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ rect36) := by
    unfold rect36
    measurability
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ, volume ((fun y : ℝ => (x, y)) ⁻¹'
        ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ rect36)) =
      if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (2 - x) else 0 := by
    intro x
    by_cases hx : 0 ≤ x ∧ x ≤ 1
    · rw [ite_eq_left hx]
      have hpre : (fun y : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ rect36) = Set.Icc x 2 := by
        ext y
        constructor
        · intro hy
          have hsum : x ≤ y := by simpa using hy.1
          have hrect : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) :=
            (mem_rect36_iff x y).mp hy.2
          exact ⟨hsum, hrect.2.2⟩
        · intro hy
          have hy' : x ≤ y ∧ y ≤ 2 := by simpa [Set.mem_Icc] using hy
          have hrect : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) :=
            ⟨hx, ⟨le_trans hx.1 hy'.1, hy'.2⟩⟩
          refine ⟨hy'.1, ?_⟩
          change (x, y) ∈ rect36
          exact (mem_rect36_iff x y).mpr hrect
      rw [hpre, Real.volume_Icc]
    · rw [ite_eq_right hx]
      have hempty : (fun y : ℝ => (x, y)) ⁻¹'
          ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ rect36) = ∅ := by
        ext y
        constructor
        · intro hy
          have hrect : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 2) :=
            (mem_rect36_iff x y).mp hy.2
          exact hx hrect.1
        · intro hy; exact hy.elim
      rw [hempty, measure_empty]
  simp_rw [hsec]
  have hfun : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (2 - x) else 0) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (-1 * x + 2)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hx' : 0 ≤ x ∧ x ≤ 1 := by simpa [Set.mem_Icc] using hx
      rw [Set.indicator_of_mem hx, ite_eq_left hx']
      congr 1
      ring
    · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
      rw [Set.indicator_of_notMem hx, ite_eq_right hx']
  rw [hfun, lintegral_indicator measurableSet_Icc,
    lintegral_Icc_ofReal_linear 0 1 (-1) 2 (by norm_num)
      (fun x hx => by linarith [hx.2])]
  congr 1
  ring

theorem p3_6_1 : p3_6_1_stmt := by
  have hprob : IsProbabilityMeasure uniform36 := uniform36_prob
  refine ⟨hprob, ?_⟩
  have hSmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := by measurability
  rw [uniform36_real_apply _ hSmeas, measureReal_def, volume_leq36,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

theorem p3_6_2 : p3_6_2_stmt := by
  haveI : IsProbabilityMeasure uniform36 := uniform36_prob
  have hprob : IsProbabilityMeasure lawZ36 := by
    unfold lawZ36
    infer_instance
  refine ⟨hprob, ?_⟩
  intro z
  unfold lawZ36
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  change uniform36.real {p : ℝ × ℝ | p.1 + p.2 ≤ z} = cdfZ36 z
  have hSmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ z} := by measurability
  rw [uniform36_real_apply _ hSmeas]
  have hset : {p : ℝ × ℝ | p.1 + p.2 ≤ z} ∩ rect36 = D36 z := rfl
  rw [hset, volumeReal_D36]
  unfold cdfZ36
  by_cases hz0 : z < 0
  · rw [ite_eq_left hz0, ite_eq_left hz0]
    ring
  · rw [ite_eq_right hz0, ite_eq_right hz0]
    by_cases hz1 : z ≤ 1
    · rw [ite_eq_left hz1, ite_eq_left hz1]
      ring
    · rw [ite_eq_right hz1, ite_eq_right hz1]
      by_cases hz2 : z ≤ 2
      · rw [ite_eq_left hz2, ite_eq_left hz2]
        ring
      · rw [ite_eq_right hz2, ite_eq_right hz2]
        by_cases hz3 : z ≤ 3
        · rw [ite_eq_left hz3, ite_eq_left hz3]
          ring
        · rw [ite_eq_right hz3, ite_eq_right hz3]
          norm_num

theorem p3_6 : p3_6_stmt := ⟨p3_6_1, p3_6_2⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p3_6
