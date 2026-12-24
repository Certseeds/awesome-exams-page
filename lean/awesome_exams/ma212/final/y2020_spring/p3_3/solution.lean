module

public import awesome_exams.ma212.final.y2020_spring.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

namespace awesome_exams.ma212.final.y2020_spring.p3_3

public section

open MeasureTheory
open scoped ENNReal

private lemma density33_nonneg_of_nonneg_a {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ density33 a x y := by
  unfold density33
  split_ifs with h
  · have hx : 0 ≤ x := h.1
    have hy : 0 ≤ y := h.2.2.1
    nlinarith [sq_nonneg x, mul_nonneg (mul_nonneg ha hx) hy]
  · exact le_rfl

private lemma inner_y33 (a x : ℝ) :
    (∫ y : ℝ, density33 a x y ∂volume) =
      if 0 ≤ x ∧ x ≤ 1 then 2 * x ^ 2 + 2 * a * x else 0 := by
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · have hfun : (fun y : ℝ => density33 a x y) =
        (Set.Icc (0 : ℝ) 2).indicator (fun y => x ^ 2 + a * x * y) := by
      funext y
      unfold density33
      by_cases hy : 0 ≤ y ∧ y ≤ 2
      · have hmem : y ∈ Set.Icc (0 : ℝ) 2 := hy
        rw [if_pos ⟨hx.1, hx.2, hy.1, hy.2⟩, Set.indicator_of_mem hmem]
      · have hnot : y ∉ Set.Icc (0 : ℝ) 2 := by simpa [Set.mem_Icc] using hy
        rw [if_neg (by intro h; exact hnot ⟨h.2.2.1, h.2.2.2⟩), Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator measurableSet_Icc]
    have hconv : (∫ y in Set.Icc (0 : ℝ) 2, x ^ 2 + a * x * y ∂volume) =
        ∫ y in (0 : ℝ)..2, x ^ 2 + a * x * y := by
      calc
        (∫ y in Set.Icc (0 : ℝ) 2, x ^ 2 + a * x * y ∂volume)
            = ∫ y in Set.Ioo (0 : ℝ) 2, x ^ 2 + a * x * y ∂volume :=
          MeasureTheory.integral_Icc_eq_integral_Ioo
        _ = ∫ y in Set.Ioc (0 : ℝ) 2, x ^ 2 + a * x * y ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ y in (0 : ℝ)..2, x ^ 2 + a * x * y :=
          (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [hconv]
    rw [intervalIntegral.integral_add
      (f := fun y : ℝ => x ^ 2) (g := fun y : ℝ => a * x * y)
      intervalIntegrable_const
      ((Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun y : ℝ => a * x * y) 0 2))]
    rw [intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => y) = fun y : ℝ => y ^ 1 by funext y; ring]
    rw [integral_pow 1]
    rw [if_pos hx]
    norm_num
    ring
  · have hfun : (fun y : ℝ => density33 a x y) = fun _ => (0 : ℝ) := by
      funext y
      unfold density33
      rw [if_neg]
      intro h
      exact hx ⟨h.1, h.2.1⟩
    rw [hfun, integral_zero, if_neg hx]

private lemma inner_x33 (a y : ℝ) :
    (∫ x : ℝ, density33 a x y ∂volume) =
      if 0 ≤ y ∧ y ≤ 2 then 1 / 3 + a * y / 2 else 0 := by
  by_cases hy : 0 ≤ y ∧ y ≤ 2
  · have hfun : (fun x : ℝ => density33 a x y) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x => x ^ 2 + a * x * y) := by
      funext x
      unfold density33
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · have hmem : x ∈ Set.Icc (0 : ℝ) 1 := hx
        rw [if_pos ⟨hx.1, hx.2, hy.1, hy.2⟩, Set.indicator_of_mem hmem]
      · have hnot : x ∉ Set.Icc (0 : ℝ) 1 := by simpa [Set.mem_Icc] using hx
        rw [if_neg (by intro h; exact hnot ⟨h.1, h.2.1⟩), Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator measurableSet_Icc]
    have hconv : (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 + a * x * y ∂volume) =
        ∫ x in (0 : ℝ)..1, x ^ 2 + a * x * y := by
      calc
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 + a * x * y ∂volume)
            = ∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 + a * x * y ∂volume :=
          MeasureTheory.integral_Icc_eq_integral_Ioo
        _ = ∫ x in Set.Ioc (0 : ℝ) 1, x ^ 2 + a * x * y ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ x in (0 : ℝ)..1, x ^ 2 + a * x * y :=
          (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hconv]
    rw [intervalIntegral.integral_add
      (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => a * x * y)
      ((Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun x : ℝ => x ^ 2) 0 1))
      ((Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun x : ℝ => a * x * y) 0 1))]
    rw [integral_pow 2]
    rw [show (fun x : ℝ => a * x * y) = fun x : ℝ => (a * y) * x by funext x; ring]
    rw [intervalIntegral.integral_const_mul]
    rw [show (fun x : ℝ => x) = fun x : ℝ => x ^ 1 by funext x; ring]
    rw [integral_pow 1]
    rw [if_pos hy]
    norm_num
    ring
  · have hfun : (fun x : ℝ => density33 a x y) = fun _ => (0 : ℝ) := by
      funext x
      unfold density33
      rw [if_neg]
      intro h
      exact hy ⟨h.2.2.1, h.2.2.2⟩
    rw [hfun, integral_zero, if_neg hy]

private lemma measurable_density33 (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => density33 a p.1 p.2) := by
  unfold density33
  apply Measurable.ite ?_ ?_ measurable_const
  · measurability
  · fun_prop

private lemma integrable_density33 (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => density33 a p.1 p.2) (volume.prod volume) := by
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2
  have hRmeas : MeasurableSet R := by dsimp [R]; measurability
  have hvolR : (volume.prod volume) R < ⊤ := by
    dsimp [R]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hIntR : IntegrableOn (fun p : ℝ × ℝ => density33 a p.1 p.2) R (volume.prod volume) := by
    refine MeasureTheory.IntegrableOn.of_bound hvolR ?_ (1 + 2 * |a|) ?_
    · exact (measurable_density33 a).aestronglyMeasurable
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · unfold density33
        split_ifs with h
        · have hx0 : 0 ≤ p.1 := h.1
          have hx1 : p.1 ≤ 1 := h.2.1
          have hy0 : 0 ≤ p.2 := h.2.2.1
          have hy1 : p.2 ≤ 2 := h.2.2.2
          have hxy_le : p.1 * p.2 ≤ 2 := by nlinarith [hx0, hx1, hy0, hy1]
          have hsq_le : p.1 ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
          have ha_low : -(2 * |a|) ≤ a * (p.1 * p.2) := by
            have h1 : -|a| ≤ a := neg_abs_le a
            have h2 : 0 ≤ p.1 * p.2 := mul_nonneg hx0 hy0
            nlinarith [h1, h2, abs_nonneg a, hxy_le]
          nlinarith [hx0, hx1, hy0, hy1, hsq_le, hxy_le, abs_nonneg a]
        · norm_num
          linarith [abs_nonneg a]
      · unfold density33
        split_ifs with h
        · have hx0 : 0 ≤ p.1 := h.1
          have hx1 : p.1 ≤ 1 := h.2.1
          have hy0 : 0 ≤ p.2 := h.2.2.1
          have hy1 : p.2 ≤ 2 := h.2.2.2
          have hxy_le : p.1 * p.2 ≤ 2 := by nlinarith [hx0, hx1, hy0, hy1]
          have hsq_le : p.1 ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
          have ha_up : a ≤ |a| := le_abs_self a
          have h2 : 0 ≤ p.1 * p.2 := mul_nonneg hx0 hy0
          nlinarith [hx0, hx1, hy0, hy1, hsq_le, hxy_le, abs_nonneg a, ha_up]
        · norm_num
          linarith [abs_nonneg a]
  have hEqInd : (fun p : ℝ × ℝ => density33 a p.1 p.2) =
      R.indicator (fun p : ℝ × ℝ => density33 a p.1 p.2) := by
    funext p
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      unfold density33
      rw [if_neg]
      intro h
      apply hp
      dsimp [R]
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  rw [hEqInd]
  exact (integrable_indicator_iff hRmeas).2 hIntR

private lemma withDensity_apply_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) {s : Set α}
    (hs : MeasurableSet s) (hint : IntegrableOn g s μ) :
    (μ.withDensity (fun a => ENNReal.ofReal (g a))) s =
      ENNReal.ofReal (∫ a in s, g a ∂μ) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s) hint
    (ae_of_all _ hg_nn)).symm

private lemma inner_y33_indicator (a : ℝ) :
    (fun x : ℝ => (if 0 ≤ x ∧ x ≤ 1 then 2 * x ^ 2 + 2 * a * x else (0 : ℝ))) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => 2 * x ^ 2 + 2 * a * x) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hx' : 0 ≤ x ∧ x ≤ 1 := hx
    rw [if_pos hx', Set.indicator_of_mem hx]
  · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
    rw [if_neg hx', Set.indicator_of_notMem hx]

private lemma integral_density33 (a : ℝ) :
    ∫ p : ℝ × ℝ, density33 a p.1 p.2 ∂(volume.prod volume) = 2 / 3 + a := by
  rw [integral_prod _ (integrable_density33 a)]
  simp_rw [inner_y33]
  rw [inner_y33_indicator a]
  rw [integral_indicator measurableSet_Icc]
  have hconv : (∫ x in Set.Icc (0 : ℝ) 1, 2 * x ^ 2 + 2 * a * x ∂volume) =
      ∫ x in (0 : ℝ)..1, 2 * x ^ 2 + 2 * a * x := by
    calc
      (∫ x in Set.Icc (0 : ℝ) 1, 2 * x ^ 2 + 2 * a * x ∂volume)
          = ∫ x in Set.Ioo (0 : ℝ) 1, 2 * x ^ 2 + 2 * a * x ∂volume :=
        MeasureTheory.integral_Icc_eq_integral_Ioo
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, 2 * x ^ 2 + 2 * a * x ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (0 : ℝ)..1, 2 * x ^ 2 + 2 * a * x :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hconv]
  rw [intervalIntegral.integral_add
    (f := fun x : ℝ => 2 * x ^ 2) (g := fun x : ℝ => 2 * a * x)
    ((Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun x : ℝ => 2 * x ^ 2) 0 1))
    ((Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun x : ℝ => 2 * a * x) 0 1))]
  rw [show (fun x : ℝ => 2 * x ^ 2) = fun x : ℝ => (2 : ℝ) * x ^ 2 by rfl]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_pow 2]
  rw [show (fun x : ℝ => 2 * a * x) = fun x : ℝ => (2 * a) * x by rfl]
  rw [intervalIntegral.integral_const_mul]
  rw [show (fun x : ℝ => x) = fun x : ℝ => x ^ 1 by funext x; ring]
  rw [integral_pow 1]
  norm_num
  ring

private lemma validDensity33_iff (a : ℝ) : ValidDensity33 a ↔ a = 1 / 3 := by
  constructor
  · intro h
    have hnonneg := h.1
    have hprob := h.2
    have ha_nonneg : 0 ≤ a := by
      by_contra hnot
      have hneg : a < 0 := lt_of_not_ge hnot
      rcases le_total (-1 : ℝ) a with hge | hlt
      · have hx0 : 0 ≤ -a := by linarith
        have hx1 : -a ≤ 1 := by linarith
        have hd := hnonneg (-a) 2
        unfold density33 at hd
        rw [if_pos ⟨hx0, hx1, by norm_num, by norm_num⟩] at hd
        nlinarith [hneg]
      · have hd := hnonneg 1 2
        unfold density33 at hd
        rw [if_pos ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩] at hd
        nlinarith
    have htot : jointMeasure33 a Set.univ = ENNReal.ofReal (2 / 3 + a) := by
      unfold jointMeasure33
      rw [withDensity_apply_eq_ofReal (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a ha_nonneg p.1 p.2) MeasurableSet.univ
        (integrable_density33 a).integrableOn]
      rw [show (∫ p in Set.univ, density33 a p.1 p.2 ∂(volume.prod volume)) =
          ∫ p : ℝ × ℝ, density33 a p.1 p.2 ∂(volume.prod volume) by simp]
      rw [integral_density33]
    have h1 : ENNReal.ofReal (2 / 3 + a) = 1 := by
      rw [← htot]
      exact hprob.measure_univ
    have hreal : 2 / 3 + a = 1 := ENNReal.ofReal_eq_one.mp h1
    linarith
  · intro ha
    subst ha
    constructor
    · exact density33_nonneg_of_nonneg_a (by norm_num)
    · constructor
      unfold jointMeasure33
      rw [withDensity_apply_eq_ofReal (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a (by norm_num : (0 : ℝ) ≤ 1 / 3) p.1 p.2)
        MeasurableSet.univ (integrable_density33 (1 / 3)).integrableOn]
      rw [show (∫ p in Set.univ, density33 (1 / 3) p.1 p.2 ∂(volume.prod volume)) =
          ∫ p : ℝ × ℝ, density33 (1 / 3) p.1 p.2 ∂(volume.prod volume) by simp]
      rw [integral_density33 (1 / 3)]
      norm_num

private lemma eventSumGE33_measurable : MeasurableSet eventSumGE33 := by
  unfold eventSumGE33
  measurability

private lemma withDensity_real_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) {s : Set α}
    (hs : MeasurableSet s) (hint : IntegrableOn g s μ) :
    (μ.withDensity (fun a => ENNReal.ofReal (g a))).real s = ∫ a in s, g a ∂μ := by
  rw [Measure.real, withDensity_apply_eq_ofReal hg_nn hs hint,
    ENNReal.toReal_ofReal (integral_nonneg fun a => hg_nn a)]

private lemma inner_event33 (x : ℝ) :
    (∫ y : ℝ, eventSumGE33.indicator
        (fun p : ℝ × ℝ => density33 (1 / 3) p.1 p.2) (x, y) ∂volume) =
      if 0 ≤ x ∧ x ≤ 1 then x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 else 0 := by
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · have hfun : (fun y : ℝ => eventSumGE33.indicator
        (fun p : ℝ × ℝ => density33 (1 / 3) p.1 p.2) (x, y)) =
        (Set.Icc (1 - x) 2).indicator (fun y => x ^ 2 + (1 / 3) * x * y) := by
      funext y
      unfold eventSumGE33 density33
      by_cases hy : 1 - x ≤ y ∧ y ≤ 2
      · have hy0 : 0 ≤ y := by linarith [hy.1, hx.2]
        have hy2 : y ≤ 2 := hy.2
        have hcond : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 2 := ⟨hx.1, hx.2, hy0, hy2⟩
        have hevent : (x, y) ∈ {p : ℝ × ℝ | 1 ≤ p.1 + p.2} := by
          simp only [Set.mem_ofPred_eq]
          linarith [hy.1]
        have hmem : y ∈ Set.Icc (1 - x) 2 := hy
        rw [Set.indicator_of_mem hevent, if_pos hcond, Set.indicator_of_mem hmem]
      · have hnotmem : y ∉ Set.Icc (1 - x) 2 := by simpa [Set.mem_Icc] using hy
        rw [Set.indicator_of_notMem hnotmem]
        by_cases hev : (x, y) ∈ {p : ℝ × ℝ | 1 ≤ p.1 + p.2}
        · have hle : 1 - x ≤ y := by
            simp only [Set.mem_ofPred_eq] at hev
            linarith
          have hgt : 2 < y := by
            have := hy; push Not at this; exact this hle
          have hcond : ¬ (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 2) := by
            intro h; linarith [h.2.2.2, hgt]
          rw [Set.indicator_of_mem hev, if_neg hcond]
        · rw [Set.indicator_of_notMem hev]
    rw [hfun, integral_indicator measurableSet_Icc]
    have hconv : (∫ y in Set.Icc (1 - x) 2, x ^ 2 + (1 / 3) * x * y ∂volume) =
        ∫ y in (1 - x)..2, x ^ 2 + (1 / 3) * x * y := by
      calc
        (∫ y in Set.Icc (1 - x) 2, x ^ 2 + (1 / 3) * x * y ∂volume)
            = ∫ y in Set.Ioo (1 - x) 2, x ^ 2 + (1 / 3) * x * y ∂volume :=
          MeasureTheory.integral_Icc_eq_integral_Ioo
        _ = ∫ y in Set.Ioc (1 - x) 2, x ^ 2 + (1 / 3) * x * y ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ y in (1 - x)..2, x ^ 2 + (1 / 3) * x * y :=
          (intervalIntegral.integral_of_le (by linarith [hx.2])).symm
    rw [hconv]
    rw [intervalIntegral.integral_add
      (f := fun y : ℝ => x ^ 2) (g := fun y : ℝ => (1 / 3) * x * y)
      intervalIntegrable_const
      ((Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun y : ℝ => (1 / 3) * x * y) _ _))]
    rw [intervalIntegral.integral_const]
    rw [show (fun y : ℝ => (1 / 3) * x * y) = fun y : ℝ => ((1 / 3) * x) * y by
      funext y; rfl]
    rw [intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => y) = fun y : ℝ => y ^ 1 by funext y; ring]
    rw [integral_pow 1]
    rw [if_pos hx]
    ring
  · have hfun : (fun y : ℝ => eventSumGE33.indicator
        (fun p : ℝ × ℝ => density33 (1 / 3) p.1 p.2) (x, y)) = fun _ => (0 : ℝ) := by
      funext y
      unfold eventSumGE33 density33
      by_cases hev : (x, y) ∈ {p : ℝ × ℝ | 1 ≤ p.1 + p.2}
      · rw [Set.indicator_of_mem hev, if_neg]
        intro h
        exact hx ⟨h.1, h.2.1⟩
      · rw [Set.indicator_of_notMem hev]
    rw [hfun, integral_zero, if_neg hx]

private lemma integral_event_inner :
    (∫ x : ℝ, (if 0 ≤ x ∧ x ≤ 1 then
      x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 else (0 : ℝ)) ∂volume) = 65 / 72 := by
  have hEq : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then
      x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 else (0 : ℝ)) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun x : ℝ => x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hx' : 0 ≤ x ∧ x ≤ 1 := hx
      rw [if_pos hx', Set.indicator_of_mem hx]
    · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
      rw [if_neg hx', Set.indicator_of_notMem hx]
  rw [hEq, integral_indicator measurableSet_Icc]
  have hconv : (∫ x in Set.Icc (0 : ℝ) 1,
      x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 ∂volume) =
      ∫ x in (0 : ℝ)..1, x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 := by
    calc
      (∫ x in Set.Icc (0 : ℝ) 1,
          x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 ∂volume)
          = ∫ x in Set.Ioo (0 : ℝ) 1,
              x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 ∂volume :=
        MeasureTheory.integral_Icc_eq_integral_Ioo
      _ = ∫ x in Set.Ioc (0 : ℝ) 1,
              x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (0 : ℝ)..1,
              x / 2 + (4 / 3) * x ^ 2 + (5 / 6) * x ^ 3 :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hconv]
  change (∫ x in (0 : ℝ)..1, (x / 2 + (4 / 3) * x ^ 2) + (5 / 6) * x ^ 3) = 65 / 72
  rw [intervalIntegral.integral_add
    (f := fun x : ℝ => x / 2 + (4 / 3) * x ^ 2) (g := fun x : ℝ => (5 / 6) * x ^ 3)
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => x / 2 + (4 / 3) * x ^ 2) 0 1))
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => (5 / 6) * x ^ 3) 0 1))]
  rw [intervalIntegral.integral_add
    (f := fun x : ℝ => x / 2) (g := fun x : ℝ => (4 / 3) * x ^ 2)
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => x / 2) 0 1))
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => (4 / 3) * x ^ 2) 0 1))]
  rw [show (fun x : ℝ => x / 2) = fun x : ℝ => (1 / 2 : ℝ) * x by
    funext x; ring]
  rw [intervalIntegral.integral_const_mul]
  rw [show (fun x : ℝ => x) = fun x : ℝ => x ^ 1 by funext x; ring]
  rw [integral_pow 1]
  rw [intervalIntegral.integral_const_mul, integral_pow 2]
  rw [intervalIntegral.integral_const_mul, integral_pow 3]
  norm_num

private lemma jointMeasure33_eventSumGE :
    (jointMeasure33 (1 / 3)).real eventSumGE33 = 65 / 72 := by
  unfold jointMeasure33
  rw [withDensity_real_eq_integral
    (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a (by norm_num : (0 : ℝ) ≤ 1 / 3) p.1 p.2)
    eventSumGE33_measurable (integrable_density33 (1 / 3)).integrableOn]
  rw [← integral_indicator eventSumGE33_measurable]
  have hIntInd : Integrable (fun p : ℝ × ℝ => eventSumGE33.indicator
      (fun q : ℝ × ℝ => density33 (1 / 3) q.1 q.2) p) (volume.prod volume) :=
    (integrable_indicator_iff eventSumGE33_measurable).2
      (integrable_density33 (1 / 3)).integrableOn
  rw [integral_prod _ hIntInd]
  simp_rw [inner_event33]
  rw [integral_event_inner]

private lemma integral_Icc_quadratic {a b c2 c1 : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc a b, c2 * x ^ 2 + c1 * x ∂volume) =
      c2 * ((b ^ 3 - a ^ 3) / 3) + c1 * ((b ^ 2 - a ^ 2) / 2) := by
  have hconv : (∫ x in Set.Icc a b, c2 * x ^ 2 + c1 * x ∂volume) =
      ∫ x in a..b, c2 * x ^ 2 + c1 * x := by
    calc
      (∫ x in Set.Icc a b, c2 * x ^ 2 + c1 * x ∂volume)
          = ∫ x in Set.Ioo a b, c2 * x ^ 2 + c1 * x ∂volume :=
        MeasureTheory.integral_Icc_eq_integral_Ioo
      _ = ∫ x in Set.Ioc a b, c2 * x ^ 2 + c1 * x ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in a..b, c2 * x ^ 2 + c1 * x :=
        (intervalIntegral.integral_of_le hab).symm
  rw [hconv]
  rw [intervalIntegral.integral_add
    (f := fun x : ℝ => c2 * x ^ 2) (g := fun x : ℝ => c1 * x)
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => c2 * x ^ 2) a b))
    ((Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => c1 * x) a b))]
  rw [intervalIntegral.integral_const_mul, integral_pow 2]
  rw [show (fun x : ℝ => c1 * x) = fun x : ℝ => c1 * x ^ 1 by funext x; ring]
  rw [intervalIntegral.integral_const_mul, integral_pow 1]
  norm_num

private lemma inner_y_Icc01 (x : ℝ) :
    (∫ y in Set.Icc (0 : ℝ) 1, density33 (1 / 3) x y ∂volume) =
      if 0 ≤ x ∧ x ≤ 1 then x ^ 2 + x / 6 else 0 := by
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · have hEq : Set.EqOn (fun y : ℝ => density33 (1 / 3) x y)
        (fun y : ℝ => x ^ 2 + (1 / 3) * x * y) (Set.Icc (0 : ℝ) 1) := by
      intro y hy
      have hy' : 0 ≤ y ∧ y ≤ 1 := hy
      dsimp only
      unfold density33
      rw [if_pos (by exact ⟨hx.1, hx.2, hy'.1, by linarith [hy'.2]⟩)]
    rw [setIntegral_congr_fun measurableSet_Icc hEq]
    have hconv : (∫ y in Set.Icc (0 : ℝ) 1, x ^ 2 + (1 / 3) * x * y ∂volume) =
        ∫ y in (0 : ℝ)..1, x ^ 2 + (1 / 3) * x * y := by
      calc
        (∫ y in Set.Icc (0 : ℝ) 1, x ^ 2 + (1 / 3) * x * y ∂volume)
            = ∫ y in Set.Ioo (0 : ℝ) 1, x ^ 2 + (1 / 3) * x * y ∂volume :=
          MeasureTheory.integral_Icc_eq_integral_Ioo
        _ = ∫ y in Set.Ioc (0 : ℝ) 1, x ^ 2 + (1 / 3) * x * y ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ y in (0 : ℝ)..1, x ^ 2 + (1 / 3) * x * y :=
          (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hconv]
    rw [intervalIntegral.integral_add
      (f := fun y : ℝ => x ^ 2) (g := fun y : ℝ => (1 / 3) * x * y)
      intervalIntegrable_const
      ((Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun y : ℝ => (1 / 3) * x * y) 0 1))]
    rw [intervalIntegral.integral_const]
    rw [show (fun y : ℝ => (1 / 3) * x * y) = fun y : ℝ => ((1 / 3) * x) * y by
      funext y; rfl]
    rw [intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => y) = fun y : ℝ => y ^ 1 by funext y; ring]
    rw [integral_pow 1]
    rw [if_pos hx]
    ring
  · have hzero : Set.EqOn (fun y : ℝ => density33 (1 / 3) x y)
        (fun _ : ℝ => (0 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
      intro y hy
      dsimp only
      unfold density33
      rw [if_neg]
      intro h
      exact hx ⟨h.1, h.2.1⟩
    rw [setIntegral_congr_fun measurableSet_Icc hzero]
    rw [integral_zero, if_neg hx]

private lemma integral_inner_y_full_A :
    (∫ x in Set.Icc (0 : ℝ) (1 / 2), (if 0 ≤ x ∧ x ≤ 1 then 2 * x ^ 2 + 2 * (1 / 3) * x else (0 : ℝ)) ∂volume) = 1 / 6 := by
  have hcongr : Set.EqOn (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then 2 * x ^ 2 + 2 * (1 / 3) * x else (0 : ℝ))
      (fun x : ℝ => (2 : ℝ) * x ^ 2 + (2 / 3 : ℝ) * x) (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    dsimp only
    rw [if_pos (by exact ⟨hx0, hx1⟩)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  rw [integral_Icc_quadratic (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma integral_inner_y_Icc01_A :
    (∫ x in Set.Icc (0 : ℝ) (1 / 2), (if 0 ≤ x ∧ x ≤ 1 then x ^ 2 + x / 6 else (0 : ℝ)) ∂volume) = 1 / 16 := by
  have hcongr : Set.EqOn (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then x ^ 2 + x / 6 else (0 : ℝ))
      (fun x : ℝ => (1 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x) (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    dsimp only
    rw [if_pos (by exact ⟨hx0, hx1⟩)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  rw [integral_Icc_quadratic (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma integral_inner_y_Icc01_full :
    (∫ x : ℝ, (if 0 ≤ x ∧ x ≤ 1 then x ^ 2 + x / 6 else (0 : ℝ)) ∂volume) = 5 / 12 := by
  have hEq : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then x ^ 2 + x / 6 else (0 : ℝ)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => x ^ 2 + x / 6) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hx' : 0 ≤ x ∧ x ≤ 1 := hx
      rw [if_pos hx', Set.indicator_of_mem hx]
    · have hx' : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
      rw [if_neg hx', Set.indicator_of_notMem hx]
  rw [hEq, integral_indicator measurableSet_Icc]
  have hcongr : Set.EqOn (fun x : ℝ => x ^ 2 + x / 6)
      (fun x : ℝ => (1 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x) (Set.Icc (0 : ℝ) 1) := by
    intro x hx; dsimp only; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  rw [integral_Icc_quadratic (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

private lemma joint_rect33 :
    jointMeasure33 (1 / 3) ((Set.Icc (0 : ℝ) (1 / 2)) ×ˢ (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 / 16) := by
  unfold jointMeasure33
  have hmeasure : MeasurableSet ((Set.Icc (0 : ℝ) (1 / 2)) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [withDensity_apply_eq_ofReal
    (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a (by norm_num : (0 : ℝ) ≤ 1 / 3) p.1 p.2)
    hmeasure (integrable_density33 (1 / 3)).integrableOn]
  congr 1
  rw [setIntegral_prod _ (integrable_density33 (1 / 3)).integrableOn]
  simp_rw [inner_y_Icc01]
  rw [integral_inner_y_Icc01_A]

private lemma margX_rect33 :
    margX33 (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 6) := by
  unfold margX33
  rw [MeasureTheory.Measure.map_apply measurable_fst measurableSet_Icc]
  have hpre : Prod.fst ⁻¹' (Set.Icc (0 : ℝ) (1 / 2)) =
      (Set.Icc (0 : ℝ) (1 / 2)) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [hpre]
  unfold jointMeasure33
  rw [withDensity_apply_eq_ofReal
    (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a (by norm_num : (0 : ℝ) ≤ 1 / 3) p.1 p.2)
    (measurableSet_Icc.prod MeasurableSet.univ) (integrable_density33 (1 / 3)).integrableOn]
  congr 1
  rw [setIntegral_prod _ (integrable_density33 (1 / 3)).integrableOn]
  simp_rw [Measure.restrict_univ]
  simp_rw [inner_y33]
  exact integral_inner_y_full_A

private lemma margY_rect33 :
    margY33 (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (5 / 12) := by
  unfold margY33
  rw [MeasureTheory.Measure.map_apply measurable_snd measurableSet_Icc]
  have hpre : Prod.snd ⁻¹' (Set.Icc (0 : ℝ) 1) =
      (Set.univ : Set ℝ) ×ˢ (Set.Icc (0 : ℝ) 1) := by ext p; simp
  rw [hpre]
  unfold jointMeasure33
  rw [withDensity_apply_eq_ofReal
    (fun p : ℝ × ℝ => density33_nonneg_of_nonneg_a (by norm_num : (0 : ℝ) ≤ 1 / 3) p.1 p.2)
    (MeasurableSet.univ.prod measurableSet_Icc) (integrable_density33 (1 / 3)).integrableOn]
  congr 1
  rw [setIntegral_prod _ (integrable_density33 (1 / 3)).integrableOn]
  simp_rw [Measure.restrict_univ]
  simp_rw [inner_y_Icc01]
  rw [integral_inner_y_Icc01_full]

private lemma not_independent33 : ¬ independent33 := by
  haveI hJ : IsProbabilityMeasure (jointMeasure33 (1 / 3)) :=
    (((validDensity33_iff (1 / 3)).mpr rfl).2)
  haveI hX : IsProbabilityMeasure margX33 := by unfold margX33; infer_instance
  haveI hY : IsProbabilityMeasure margY33 := by unfold margY33; infer_instance
  intro h
  let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  let B : Set ℝ := Set.Icc (0 : ℝ) 1
  have hval := congrArg (fun μ : Measure (ℝ × ℝ) => μ (A ×ˢ B)) h
  unfold independent33 at h
  have hjoint : jointMeasure33 (1 / 3) (A ×ˢ B) = ENNReal.ofReal (1 / 16) := joint_rect33
  have hprod : productMarginals33 (A ×ˢ B) = ENNReal.ofReal (5 / 72) := by
    unfold productMarginals33
    rw [Measure.prod_prod]
    change margX33 A * margY33 B = ENNReal.ofReal (5 / 72)
    rw [margX_rect33, margY_rect33]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    norm_num
  rw [hjoint, hprod] at hval
  have hreal : (1 / 16 : ℝ) = 5 / 72 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hval
  norm_num at hreal

theorem p3_3_1 : p3_3_1_stmt := validDensity33_iff

theorem p3_3_2 : p3_3_2_stmt := jointMeasure33_eventSumGE

theorem p3_3_3 : p3_3_3_stmt := not_independent33

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.final.y2020_spring.p3_3
