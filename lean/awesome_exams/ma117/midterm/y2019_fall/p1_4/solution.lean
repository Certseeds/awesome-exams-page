module

public import awesome_exams.ma117.midterm.y2019_fall.p1_4.statement

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_4

open MeasureTheory
open scoped Topology

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  intro f hcont heven
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have huIcc {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      Set.uIcc a b ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro y hy
    simp only [Set.uIcc] at hy
    rcases hy with ⟨hy1, hy2⟩
    have hmin : (-1 : ℝ) ≤ min a b := le_min ha.1 hb.1
    have hmax : max a b ≤ (1 : ℝ) := max_le ha.2 hb.2
    exact ⟨le_trans hmin hy1, le_trans hy2 hmax⟩
  constructor
  · intro x hx
    have hcongr1 : (∫ t in (0 : ℝ)..x, f (-t)) = ∫ t in (0 : ℝ)..x, f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply heven t
      apply huIcc hmem0 hx
      exact ht
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) f
    rw [hcongr1, neg_zero] at hneg
    have hsymm := intervalIntegral.integral_symm (f := f) (μ := volume) (-x) (0 : ℝ)
    linarith [hneg, hsymm]
  · intro x hx
    have : Fact (x ∈ Set.Icc (-1 : ℝ) 1) := ⟨hx⟩
    have hint : IntervalIntegrable f volume 0 x :=
      (hcont.mono (huIcc hmem0 hx)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Icc (-1 : ℝ) 1] x) volume :=
      hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hcw : ContinuousWithinAt f (Set.Icc (-1 : ℝ) 1) x := hcont x hx
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc (-1 : ℝ) 1)
      (t := Set.Icc (-1 : ℝ) 1) hint hmeas hcw).differentiableWithinAt

end

end awesome_exams.ma117.midterm.y2019_fall.p1_4
