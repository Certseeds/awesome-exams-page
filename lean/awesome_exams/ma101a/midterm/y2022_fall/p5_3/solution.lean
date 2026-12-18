module

public import awesome_exams.ma101a.midterm.y2022_fall.p5_3.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_3

open Filter
open scoped Topology

public section

/-- 第 5-3 题（判断题，答案“对”）：$\tan x$ 在 $[-\pi/3,\pi/3]$ 上一致连续。
证明：`tan` 在 $(-\pi/2,\pi/2)$ 连续，而 $[-\pi/3,\pi/3]\subset(-\pi/2,\pi/2)$；
闭区间紧致，连续函数在紧集上一致连续（Heine–Cantor）。 -/
theorem p5_3 : p5_3_stmt := by
  unfold p5_3_stmt
  apply (CompactIccSpace.isCompact_Icc
      (a := -Real.pi / 3) (b := Real.pi / 3)).uniformContinuousOn_of_continuous
  apply ContinuousOn.mono Real.continuousOn_tan_Ioo
  intro x hx
  constructor
  · have h1 : -(Real.pi / 2) < -(Real.pi / 3) := by linarith [Real.pi_pos]
    linarith [h1, hx.1]
  · have h2 : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
    linarith [h2, hx.2]

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_3
