module

public import awesome_exams.ma127.final.y2023_fall.p6.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory

namespace awesome_exams.ma127.final.y2023_fall.p6

public section

private noncomputable def D6 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ^ 2 ≤ 2 * q.1 ∧ q.1 ≤ 1 / 2}

private lemma finTwo_apply_1 (p : Fin 2 → ℝ) :
    (MeasurableEquiv.finTwoArrow p).1 = p 0 := by
  rw [MeasurableEquiv.finTwoArrow_apply]

private lemma finTwo_apply_2 (p : Fin 2 → ℝ) :
    (MeasurableEquiv.finTwoArrow p).2 = p 1 := by
  rw [MeasurableEquiv.finTwoArrow_apply]

private lemma preimage_region6 :
    MeasurableEquiv.finTwoArrow ⁻¹' D6 = region6 := by
  ext p
  simp only [Set.mem_preimage, D6, region6, Set.mem_ofPred_eq]
  rw [MeasurableEquiv.finTwoArrow_apply]

private lemma D6_measurable : MeasurableSet D6 := by
  exact (measurableSet_le (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2).measurable
      (by fun_prop : Continuous fun q : ℝ × ℝ => 2 * q.1).measurable).inter
    (measurableSet_le (by fun_prop : Continuous fun q : ℝ × ℝ => q.1).measurable
      continuous_const.measurable)

private lemma integral6_eq_D6 :
    integral6 = ∫ q in D6, q.1 ^ 2 * q.2 ^ 2 := by
  unfold integral6
  have hmeas : MeasurableSet region6 := by
    rw [← preimage_region6]
    exact D6_measurable.preimage MeasurableEquiv.finTwoArrow.measurable
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) D6
  rw [preimage_region6] at h
  rw [← h]
  refine setIntegral_congr_fun hmeas ?_
  intro p _
  dsimp only
  rw [finTwo_apply_1 p, finTwo_apply_2 p]

private noncomputable def box6 : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 : ℝ) 1

private lemma box6_compact : IsCompact box6 :=
  isCompact_Icc.prod isCompact_Icc

private lemma box6_measurable : MeasurableSet box6 :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma D6_subset_box : D6 ⊆ box6 := by
  intro q hq
  rcases hq with ⟨h1, h2⟩
  have hq2sq : 0 ≤ q.2 ^ 2 := sq_nonneg q.2
  have hq1_nonneg : 0 ≤ q.1 := by linarith
  have hq2_le : q.2 ^ 2 ≤ 1 := by linarith
  have hq2abs : |q.2| ≤ 1 := (sq_le_one_iff_abs_le_one q.2).mp hq2_le
  exact ⟨⟨hq1_nonneg, h2⟩, abs_le.mp hq2abs⟩

private lemma integral_D6_eq_iterated (F : ℝ × ℝ → ℝ)
    (hFmeas : Measurable F) (hFbd : ∀ q, q ∈ D6 → |F q| ≤ 1) :
    (∫ q in D6, F q) =
      ∫ y : ℝ, (∫ x : ℝ, D6.indicator F (x, y)) := by
  have hDmeas := D6_measurable
  rw [← integral_indicator hDmeas]
  have hmeasInd : Measurable (D6.indicator F) := hFmeas.indicator hDmeas
  have hboundInd : ∀ q, ‖D6.indicator F q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D6
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact hFbd q hq
    · rw [Set.indicator_of_notMem hq, norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict box6) := by
    rw [isFiniteMeasure_restrict]
    exact box6_compact.measure_lt_top.ne
  have hIntB : Integrable (D6.indicator F)
      ((volume : Measure (ℝ × ℝ)).restrict box6) :=
    Integrable.of_bound hmeasInd.aestronglyMeasurable 1 (Filter.Eventually.of_forall hboundInd)
  have hEqFun : box6.indicator (D6.indicator F) = D6.indicator F := by
    funext q
    by_cases hq : q ∈ D6
    · rw [Set.indicator_of_mem (D6_subset_box hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hb : q ∈ box6
      · rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hq]
      · rw [Set.indicator_of_notMem hb]
  have hIntBox : Integrable (box6.indicator (D6.indicator F))
      (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff box6_measurable).mpr hIntB
  have hIntGlobal : Integrable (D6.indicator F) (volume : Measure (ℝ × ℝ)) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable (D6.indicator F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [Measure.volume_eq_prod ℝ ℝ] at hIntGlobal
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact MeasureTheory.integral_prod_symm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (f := D6.indicator F) hIntProd

private lemma slice6_eq_Icc (y : ℝ) :
    {x : ℝ | (x, y) ∈ D6} = Set.Icc (y ^ 2 / 2) (1 / 2) := by
  ext x
  simp only [Set.mem_ofPred_eq, D6, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

private lemma inner6_eq (y : ℝ) :
    (∫ x : ℝ, D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y)) =
      if y ∈ Set.Icc (-1 : ℝ) 1 then y ^ 2 * (1 / 24 - y ^ 6 / 24) else 0 := by
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left hy]
    have hfun : (fun x : ℝ => D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y)) =
        (Set.Icc (y ^ 2 / 2) (1 / 2)).indicator (fun x : ℝ => x ^ 2 * y ^ 2) := by
      funext x
      by_cases hx : (x, y) ∈ D6
      · have hx' : x ∈ Set.Icc (y ^ 2 / 2) (1 / 2) := by
          rw [← slice6_eq_Icc y]
          exact hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : x ∉ Set.Icc (y ^ 2 / 2) (1 / 2) := by
          intro hmem
          have hxmem : x ∈ {x : ℝ | (x, y) ∈ D6} := by
            rw [slice6_eq_Icc y]
            exact hmem
          exact hx hxmem
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hfun, integral_indicator measurableSet_Icc]
    have hyabs : |y| ≤ 1 := abs_le.mpr hy
    have hy2le1 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).mpr hyabs
    have hle : y ^ 2 / 2 ≤ 1 / 2 := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hcongr : (fun x : ℝ => x ^ 2 * y ^ 2) = fun x : ℝ => y ^ 2 * x ^ 2 := by
      funext x
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    ring
  · rw [ite_eq_right hy]
    have hzero : (fun x : ℝ => D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y)) =
        fun _ : ℝ => 0 := by
      funext x
      have hnot : (x, y) ∉ D6 := by
        intro hq
        apply hy
        have hy2le1 : y ^ 2 ≤ 1 := by linarith [hq.1, hq.2]
        have hyabs : |y| ≤ 1 := sq_le_one_iff_abs_le_one y |>.mp hy2le1
        exact abs_le.mp hyabs
      rw [Set.indicator_of_notMem hnot]
    rw [hzero]
    simp

private lemma integral_inner6_eq :
    (∫ y : ℝ, (∫ x : ℝ,
        D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y))) =
      ∫ y in (-1 : ℝ)..1, y ^ 2 * (1 / 24 - y ^ 6 / 24) := by
  have hpoint : (fun y : ℝ => (∫ x : ℝ,
      D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y))) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun y : ℝ => y ^ 2 * (1 / 24 - y ^ 6 / 24)) := by
    funext y
    rw [inner6_eq y]
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · rw [ite_eq_left hy, Set.indicator_of_mem hy]
    · rw [ite_eq_right hy, Set.indicator_of_notMem hy]
  rw [hpoint, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

theorem p6 : p6_stmt := by
  unfold p6_stmt
  rw [integral6_eq_D6]
  have hmeas : Measurable (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) :=
    (show Continuous fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2 by fun_prop).measurable
  have hbd : ∀ q, q ∈ D6 → |q.1 ^ 2 * q.2 ^ 2| ≤ 1 := by
    intro q hq
    rcases hq with ⟨h1, h2⟩
    have hq1_nonneg : 0 ≤ q.1 := by nlinarith [sq_nonneg q.2]
    have hq1sq : q.1 ^ 2 ≤ 1 := by
      have hle : q.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hq1_nonneg h2 2
      have hhalf : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [hhalf] at hle
      linarith
    have hq2sq : q.2 ^ 2 ≤ 1 := by linarith
    have hprod_nonneg : 0 ≤ q.1 ^ 2 * q.2 ^ 2 := mul_nonneg (sq_nonneg q.1) (sq_nonneg q.2)
    rw [abs_of_nonneg hprod_nonneg]
    nlinarith [hq1sq, hq2sq]
  calc
    (∫ q in D6, q.1 ^ 2 * q.2 ^ 2) =
        ∫ y : ℝ, (∫ x : ℝ, D6.indicator (fun q : ℝ × ℝ => q.1 ^ 2 * q.2 ^ 2) (x, y)) :=
      integral_D6_eq_iterated _ hmeas hbd
    _ = ∫ y in (-1 : ℝ)..1, y ^ 2 * (1 / 24 - y ^ 6 / 24) := integral_inner6_eq
    _ = 1 / 54 := by
      have hcongr : (fun y : ℝ => y ^ 2 * (1 / 24 - y ^ 6 / 24)) =
          fun y : ℝ => (1 / 24 : ℝ) * y ^ 2 - (1 / 24 : ℝ) * y ^ 8 := by
        funext y
        ring
      rw [hcongr]
      have hI2 : IntervalIntegrable (fun y : ℝ => (1 / 24 : ℝ) * y ^ 2) volume (-1) 1 := by
        apply Continuous.intervalIntegrable
        fun_prop
      have hI8 : IntervalIntegrable (fun y : ℝ => (1 / 24 : ℝ) * y ^ 8) volume (-1) 1 := by
        apply Continuous.intervalIntegrable
        fun_prop
      rw [intervalIntegral.integral_sub hI2 hI8,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      norm_num

end

end awesome_exams.ma127.final.y2023_fall.p6
