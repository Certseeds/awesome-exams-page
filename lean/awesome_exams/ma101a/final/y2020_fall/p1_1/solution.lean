module

public import awesome_exams.ma101a.final.y2020_fall.p1_1.statement
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p1_1

open Filter
open scoped Topology

public section

/-- 第 1-1 题：单调有界函数 $f$ 满足 $f(x)-f(-x)$ 在 $x\to+\infty$ 有极限。 -/
theorem p1_1 : p1_1_stmt := by
  intro f hmono hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hbddAbove : BddAbove (Set.range f) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    exact (abs_le.mp (hM x)).2
  have hbddBelow : BddBelow (Set.range f) := by
    refine ⟨-M, ?_⟩
    rintro y ⟨x, rfl⟩
    exact (abs_le.mp (hM x)).1
  rcases hmono with hmono | hanti
  · -- 单调递增情形
    have htop : Tendsto f atTop (𝓝 (⨆ x : ℝ, f x)) :=
      tendsto_atTop_ciSup hmono hbddAbove
    have hbot : Tendsto f atBot (𝓝 (⨅ x : ℝ, f x)) :=
      tendsto_atBot_ciInf hmono hbddBelow
    have hneg : Tendsto (fun x : ℝ => f (-x)) atTop (𝓝 (⨅ x : ℝ, f x)) :=
      hbot.comp tendsto_neg_atTop_atBot
    exact ⟨(⨆ x : ℝ, f x) - (⨅ x : ℝ, f x), htop.sub hneg⟩
  · -- 单调递减情形
    have htop : Tendsto f atTop (𝓝 (⨅ x : ℝ, f x)) :=
      tendsto_atTop_ciInf hanti hbddBelow
    have hbot : Tendsto f atBot (𝓝 (⨆ x : ℝ, f x)) :=
      tendsto_atBot_ciSup hanti hbddAbove
    have hneg : Tendsto (fun x : ℝ => f (-x)) atTop (𝓝 (⨆ x : ℝ, f x)) :=
      hbot.comp tendsto_neg_atTop_atBot
    exact ⟨(⨅ x : ℝ, f x) - (⨆ x : ℝ, f x), htop.sub hneg⟩

end

end awesome_exams.ma101a.final.y2020_fall.p1_1
