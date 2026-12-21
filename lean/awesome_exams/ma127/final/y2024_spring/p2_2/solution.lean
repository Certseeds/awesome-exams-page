module

public import awesome_exams.ma127.final.y2024_spring.p2_2.statement

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p2_2

open MeasureTheory Set

public section

private def Region22 : Set (ℝ × ℝ) :=
  {p | (-1 : ℝ) ≤ p.2 ∧ p.2 ≤ 0 ∧ 1 - p.2 ≤ p.1 ∧ p.1 ≤ 2}

private lemma region22_closed : IsClosed Region22 := by
  have h1 : IsClosed {p : ℝ × ℝ | (-1 : ℝ) ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ (0 : ℝ)} :=
    isClosed_le continuous_snd continuous_const
  have h3 : IsClosed {p : ℝ × ℝ | 1 - p.2 ≤ p.1} := by
    have hf : Continuous (fun p : ℝ × ℝ => (1 : ℝ) - p.2) := by fun_prop
    have hg : Continuous (fun p : ℝ × ℝ => p.1) := by fun_prop
    exact isClosed_le hf hg
  have h4 : IsClosed {p : ℝ × ℝ | p.1 ≤ (2 : ℝ)} := by
    have hf : Continuous (fun p : ℝ × ℝ => p.1) := by fun_prop
    exact isClosed_le hf continuous_const
  have hR : Region22 = {p : ℝ × ℝ | (-1 : ℝ) ≤ p.2} ∩
      {p : ℝ × ℝ | p.2 ≤ (0 : ℝ)} ∩
      {p : ℝ × ℝ | 1 - p.2 ≤ p.1} ∩
      {p : ℝ × ℝ | p.1 ≤ (2 : ℝ)} := by
    ext p; simp [Region22, and_assoc]
  rw [hR]
  exact ((h1.inter h2).inter h3).inter h4

private lemma region22_compact : IsCompact Region22 := by
  let K : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine IsCompact.of_isClosed_subset hK region22_closed ?_
  intro p hp
  obtain ⟨hpy1, hpy0, hxy, hx2⟩ := hp
  refine ⟨⟨?_, hx2⟩, ⟨hpy1, hpy0⟩⟩
  linarith

private lemma setIntegral_slice
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂(μ.prod ν) =
      ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
  calc
    ∫ z in s, f z ∂(μ.prod ν) = ∫ z, s.indicator f z ∂(μ.prod ν) :=
      (MeasureTheory.integral_indicator hs).symm
    _ = ∫ x, ∫ y, s.indicator f (x, y) ∂ν ∂μ :=
      MeasureTheory.integral_prod (s.indicator f)
        ((MeasureTheory.integrable_indicator_iff hs).mpr hf)
    _ = ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      have hslice : MeasurableSet {y : β | (x, y) ∈ s} :=
        hs.preimage (measurable_prodMk_left (x := x))
      have hfun : (fun y : β => s.indicator f (x, y)) =
          {y | (x, y) ∈ s}.indicator (fun y => f (x, y)) := by
        ext y
        by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
      rw [hfun]
      exact MeasureTheory.integral_indicator hslice

private lemma setIntegral_slice_snd
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂(μ.prod ν) =
      ∫ y, ∫ x in {x | (x, y) ∈ s}, f (x, y) ∂μ ∂ν := by
  calc
    ∫ z in s, f z ∂(μ.prod ν) = ∫ z, s.indicator f z ∂(μ.prod ν) :=
      (MeasureTheory.integral_indicator hs).symm
    _ = ∫ y, ∫ x, s.indicator f (x, y) ∂μ ∂ν :=
      MeasureTheory.integral_prod_symm (s.indicator f)
        ((MeasureTheory.integrable_indicator_iff hs).mpr hf)
    _ = ∫ y, ∫ x in {x | (x, y) ∈ s}, f (x, y) ∂μ ∂ν := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      have hslice : MeasurableSet {x : α | (x, y) ∈ s} :=
        hs.preimage (measurable_prodMk_right (y := y))
      have hfun : (fun x : α => s.indicator f (x, y)) =
          {x | (x, y) ∈ s}.indicator (fun x => f (x, y)) := by
        ext x
        by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
      rw [hfun]
      exact MeasureTheory.integral_indicator hslice

private lemma original_eq_setIntegral (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    original22 f = ∫ p in Region22, f p := by
  unfold original22
  have hInt : IntegrableOn f Region22 (volume : Measure (ℝ × ℝ)) :=
    hf.continuousOn.integrableOn_compact region22_compact
  change ∫ y in (-1 : ℝ)..0, ∫ x in (1 - y)..2, f (x, y) =
    ∫ p in Region22, f p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hslice := setIntegral_slice_snd
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := Region22) region22_closed.measurableSet (f := f) hInt
  rw [hslice]
  symm
  have hpoint : ∀ y : ℝ,
      ∫ x in {x | (x, y) ∈ Region22}, f (x, y) =
        (Icc (-1 : ℝ) 0).indicator
          (fun y : ℝ => ∫ x in (1 - y)..2, f (x, y)) y := by
    intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 0
    · rw [Set.indicator_of_mem hy]
      have hslice_eq : {x : ℝ | (x, y) ∈ Region22} = Icc (1 - y) 2 := by
        ext x
        simp only [Region22, mem_ofPred_eq, mem_Icc]
        constructor
        · intro hx
          obtain ⟨_, _, h1, h2⟩ := hx
          exact ⟨h1, h2⟩
        · intro hx
          obtain ⟨hpy1, hpy0⟩ := hy
          exact ⟨hpy1, hpy0, hx.1, hx.2⟩
      have hle : (1 - y) ≤ 2 := by linarith [hy.1, hy.2]
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (intervalIntegral.integral_of_le hle).symm
    · rw [Set.indicator_of_notMem hy]
      have hslice_eq : {x : ℝ | (x, y) ∈ Region22} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        apply hy
        obtain ⟨hpy1, hpy0, _, _⟩ := hx
        exact ⟨hpy1, hpy0⟩
      rw [hslice_eq]
      simp
  calc
    ∫ y : ℝ, ∫ x in {x | (x, y) ∈ Region22}, f (x, y)
        = ∫ y : ℝ, (Icc (-1 : ℝ) 0).indicator
            (fun y : ℝ => ∫ x in (1 - y)..2, f (x, y)) y := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with y
          exact hpoint y
    _ = ∫ y in Icc (-1 : ℝ) 0, ∫ x in (1 - y)..2, f (x, y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ y in (-1 : ℝ)..0, ∫ x in (1 - y)..2, f (x, y) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]

private lemma reversed_eq_setIntegral (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    reversed22 f = ∫ p in Region22, f p := by
  unfold reversed22
  have hInt : IntegrableOn f Region22 (volume : Measure (ℝ × ℝ)) :=
    hf.continuousOn.integrableOn_compact region22_compact
  change ∫ x in (1 : ℝ)..2, ∫ y in (1 - x)..0, f (x, y) =
    ∫ p in Region22, f p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hslice := setIntegral_slice
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := Region22) region22_closed.measurableSet (f := f) hInt
  rw [hslice]
  symm
  have hpoint : ∀ x : ℝ,
      ∫ y in {y | (x, y) ∈ Region22}, f (x, y) =
        (Icc (1 : ℝ) 2).indicator
          (fun x : ℝ => ∫ y in (1 - x)..0, f (x, y)) x := by
    intro x
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
      have hslice_eq : {y : ℝ | (x, y) ∈ Region22} = Icc (1 - x) 0 := by
        ext y
        simp only [Region22, mem_ofPred_eq, mem_Icc]
        constructor
        · intro hy
          obtain ⟨_, hy0, hxy, _⟩ := hy
          exact ⟨by linarith, hy0⟩
        · intro hy
          obtain ⟨hx1, hx2⟩ := hx
          exact ⟨by linarith [hx1, hy.1], hy.2, by linarith [hy.1], hx2⟩
      have hle : (1 - x) ≤ 0 := by linarith [hx.1]
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (intervalIntegral.integral_of_le hle).symm
    · rw [Set.indicator_of_notMem hx]
      have hslice_eq : {y : ℝ | (x, y) ∈ Region22} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        apply hx
        obtain ⟨hpy1, hpy0, hxy, hx2⟩ := hy
        refine ⟨?_, hx2⟩
        linarith
      rw [hslice_eq]
      simp
  calc
    ∫ x : ℝ, ∫ y in {y | (x, y) ∈ Region22}, f (x, y)
        = ∫ x : ℝ, (Icc (1 : ℝ) 2).indicator
            (fun x : ℝ => ∫ y in (1 - x)..0, f (x, y)) x := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = ∫ x in Icc (1 : ℝ) 2, ∫ y in (1 - x)..0, f (x, y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ x in (1 : ℝ)..2, ∫ y in (1 - x)..0, f (x, y) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]

theorem p2_2 : p2_2_stmt := by
  intro f hf
  rw [original_eq_setIntegral f hf, reversed_eq_setIntegral f hf]

end

end awesome_exams.ma127.final.y2024_spring.p2_2
