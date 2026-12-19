module

public import awesome_exams.ma101a.final.y2020_fall.p1_2.statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p1_2

open MeasureTheory Set Filter
open scoped Topology

public section

/-- 第 1-2 题：闭区间上的连续函数存在原函数。 -/
theorem p1_2 : p1_2_stmt := by
  intro a b hab f hf
  refine ⟨fun x : ℝ => ∫ t in a..x, f t, ?_, ?_⟩
  · -- $F(x)=\int_a^x f$ 在 $[a,b]$ 上连续
    have hf_u : ContinuousOn f (Set.uIcc a b) := by
      simpa [uIcc_of_le hab.le] using hf
    have hint : IntervalIntegrable f volume a b := hf_u.intervalIntegrable
    have hcont : ContinuousOn (fun x : ℝ => ∫ t in a..x, f t) (Set.uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval' (μ := volume) hint left_mem_uIcc
    simpa [uIcc_of_le hab.le] using hcont
  · -- 在 $[a,b]$ 上每一点处导数为 $f(x)$（区间内导数）
    intro x hx
    have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    have hcont_ax : ContinuousOn f (Set.uIcc a x) := by
      rw [uIcc_of_le hx.1]
      exact hf.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hint_ax : IntervalIntegrable f volume a x := hcont_ax.intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Icc a b] x) volume :=
      hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hder := intervalIntegral.integral_hasDerivWithinAt_right
      (a := a) (b := x) (f := f) (s := Set.Icc a b) (t := Set.Icc a b)
      hint_ax hmeas (hf.continuousWithinAt hx)
    exact hder

end

end awesome_exams.ma101a.final.y2020_fall.p1_2
