module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 5-3 题（判断题）

原题面：函数 $f(x)=\tan x$ 在 $[-\frac{\pi}{3}, \frac{\pi}{3}]$ 上一致连续。

该判断为**真**：$\tan x$ 在闭区间 $[-\pi/3,\pi/3]$ 上连续（分母 $\cos x$ 在该区间不为零），
闭区间紧致，故连续函数在紧集上一致连续（Heine–Cantor 定理）。

形式化约定：
- “$f(x)=\tan x$” 写作 `Real.tan`；
- 区间 $[-\pi/3, \pi/3]$ 写作 `Set.Icc (-Real.pi / 3) (Real.pi / 3)`；
- “一致连续” 写作 `UniformContinuousOn Real.tan (Set.Icc (-Real.pi / 3) (Real.pi / 3))`。
- 注意：$\tan$ 的极点 $\pm\pi/2$ 不在该闭区间内；端点 $\pm\pi/3$ 包含在内。
-/

/-- 第 5-3 题（判断题，答案“对”）：$\tan x$ 在 $[-\pi/3,\pi/3]$ 上一致连续。 -/
abbrev p5_3_stmt : Prop :=
  UniformContinuousOn Real.tan (Set.Icc (-Real.pi / 3) (Real.pi / 3))

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_3
