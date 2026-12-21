module

public import awesome_exams.ma127.final.y2023_spring.p2_5.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p2_5

open MeasureTheory
open scoped ENNReal

public section

private noncomputable def H25 (x y : ℝ) : ℝ :=
  if x < y then x * Real.exp (-(y ^ 3)) else 0

private lemma H25_measurable : Measurable (Function.uncurry H25) := by
  unfold H25 Function.uncurry
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
  measurability

private lemma H25_integrable :
    IntegrableOn (Function.uncurry H25) (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry H25)
      (volume.restrict (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1)) :=
    H25_measurable.aestronglyMeasurable
  have hfin : volume (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  refine IntegrableOn.of_bound hfin hmeas 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  rcases p with ⟨x, y⟩
  have hx : 0 < x ∧ x ≤ 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.1
  have hy : 0 < y ∧ y ≤ 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.2
  simp only [Function.uncurry_apply_pair, H25]
  split_ifs with hxy
  · have hexp : Real.exp (-(y ^ 3)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ y ^ 3 := pow_nonneg hy.1.le 3
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1.le, abs_of_pos (Real.exp_pos _)]
    calc x * Real.exp (-(y ^ 3)) ≤ 1 * 1 :=
          mul_le_mul hx.2 hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := by norm_num
  · simp

private lemma inner_eq1 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, H25 x y = ∫ y in x..1, x * Real.exp (-(y ^ 3)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx1]
  have hcongr : Set.EqOn (fun y => H25 x y)
      (Set.indicator (Set.Ioc x 1) (fun y => x * Real.exp (-(y ^ 3)))) (Set.Ioc (0 : ℝ) 1) := by
    intro y hy
    have hy1 : y ≤ 1 := hy.2
    unfold H25
    by_cases h : x < y
    · have hmem : y ∈ Set.Ioc x 1 := ⟨h, hy1⟩
      simp [h, hmem]
    · have hmem : y ∉ Set.Ioc x 1 := by
        simp [h]
      simp [h, hmem]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy =>
    ⟨lt_of_le_of_lt hx0 hy.1, hy.2⟩
  rw [Set.inter_eq_right.mpr hsub]

private lemma inner_eq2 (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ x in (0 : ℝ)..1, H25 x y = ∫ x in (0 : ℝ)..y, x * Real.exp (-(y ^ 3)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hy0]
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0 : ℝ) 1 →
      H25 x y = Set.indicator (Set.Ioc (0 : ℝ) y) (fun x => x * Real.exp (-(y ^ 3))) x := by
    filter_upwards [Measure.ae_ne volume y] with x hne hx
    have hx0 : 0 < x := hx.1
    unfold H25
    by_cases h : x < y
    · have hmem : x ∈ Set.Ioc (0 : ℝ) y := ⟨hx0, le_of_lt h⟩
      simp [h, hmem]
    · have hle : y < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      have hmem : x ∉ Set.Ioc (0 : ℝ) y := by
        simp only [Set.mem_Ioc, not_and, not_le]
        intro _
        exact hle
      simp [h, hmem]
  rw [setIntegral_congr_ae measurableSet_Ioc hcongr]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc (0 : ℝ) y ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨hx.1, le_trans hx.2 hy1⟩
  rw [Set.inter_eq_right.mpr hsub]

private lemma integral_swap :
    (∫ x in (0 : ℝ)..1, ∫ y in x..1, x * Real.exp (-(y ^ 3))) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, x * Real.exp (-(y ^ 3)) := by
  have houter : Set.EqOn (fun x : ℝ => ∫ y in x..1, x * Real.exp (-(y ^ 3)))
      (fun x : ℝ => ∫ y in (0 : ℝ)..1, H25 x y) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using hx
    exact (inner_eq1 x hx'.1 hx'.2).symm
  rw [intervalIntegral.integral_congr houter]
  rw [intervalIntegral_intervalIntegral_swap (a := 0) (b := 1) (c := 0) (d := 1)
    (F := H25) H25_integrable]
  have houter2 : Set.EqOn (fun y : ℝ => ∫ x in (0 : ℝ)..1, H25 x y)
      (fun y : ℝ => ∫ x in (0 : ℝ)..y, x * Real.exp (-(y ^ 3))) (Set.uIcc (0 : ℝ) 1) := by
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using hy
    exact inner_eq2 y hy'.1 hy'.2
  rw [intervalIntegral.integral_congr houter2]

private lemma final_integral :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, x * Real.exp (-(y ^ 3))) =
      (1 - Real.exp (-1)) / 6 := by
  have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..y, x * Real.exp (-(y ^ 3))) =
      Real.exp (-(y ^ 3)) * (y ^ 2 / 2) := by
    intro y
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  simp_rw [hinner]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => -(1 / 6) * Real.exp (-(z ^ 3)))
        (Real.exp (-(y ^ 3)) * (y ^ 2 / 2)) y := by
    intro y _
    have hpow : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow 3 y
    have hneg : HasDerivAt (fun z : ℝ => -(z ^ 3)) (-(3 * y ^ 2)) y := hpow.neg
    have hexp : HasDerivAt (Real.exp ∘ fun z : ℝ => -(z ^ 3))
        (Real.exp (-(y ^ 3)) * -(3 * y ^ 2)) y :=
      HasDerivAt.comp y (Real.hasDerivAt_exp (-(y ^ 3))) hneg
    have hexp' : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 3)))
        (Real.exp (-(y ^ 3)) * -(3 * y ^ 2)) y := by
      simpa only [Function.comp_def] using hexp
    have hmul := hexp'.const_mul (-(1 / 6))
    convert hmul using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => Real.exp (-(y ^ 3)) * (y ^ 2 / 2)) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-(y ^ 3)) * (y ^ 2 / 2)).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  norm_num
  ring

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt integral25
  rw [integral_swap, final_integral]

end

end awesome_exams.ma127.final.y2023_spring.p2_5
