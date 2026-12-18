module

public import awesome_exams.ma101a.midterm.y2022_fall.p5_1.statement
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Group.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_1

open Filter
open scoped Topology

public section

/-- 第 5-1 题（判断题，答案“对”）：$b_n\to b_0\ne0$ 且每项非零时，
$a_n=(\alpha b_{n+2}+\beta b_{n+1})/b_n\to\alpha+\beta$。 -/
theorem p5_1 : p5_1_stmt := by
  intro b α β b0 hbnz hb0 hb
  refine ⟨α + β, ?_⟩
  have hb2 : Tendsto (fun n : ℕ => b (n + 2)) atTop (𝓝 b0) :=
    hb.comp (Filter.tendsto_add_atTop_nat 2)
  have hb1 : Tendsto (fun n : ℕ => b (n + 1)) atTop (𝓝 b0) :=
    hb.comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n : ℕ => α * b (n + 2) + β * b (n + 1)) atTop
      (𝓝 (α * b0 + β * b0)) :=
    (Filter.Tendsto.const_mul α hb2).add (Filter.Tendsto.const_mul β hb1)
  have hquot : Tendsto
      (fun n : ℕ => (α * b (n + 2) + β * b (n + 1)) / b n) atTop
      (𝓝 ((α * b0 + β * b0) / b0)) :=
    Filter.Tendsto.div hnum hb hb0
  have hval : (α * b0 + β * b0) / b0 = α + β := by
    field_simp [hb0]
  rwa [hval] at hquot

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_1
