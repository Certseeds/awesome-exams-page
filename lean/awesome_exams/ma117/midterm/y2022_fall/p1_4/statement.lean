module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 1-4 题

题面：设
`f(x) = (1 - cos x) / x`（`x > 0`），`f(x) = x sin(1/(x - 1))`（`x ≤ 0`）。
则下列哪项一定成立？
(A) `lim_{x→0} f(x)` 不存在；
(B) `lim_{x→0} f(x)` 存在且 `f` 在 `x = 0` 不连续；
(C) `f` 在 `x = 0` 连续但不可导；
(D) `f` 在 `x = 0` 可导。

正确选项为 (C)。
建模要点：定义 `f14` 如上（采用 `0 < x` 的分段 If 表达式）。
右极限 `(1 - cos x)/x → 0`，左极限 `x sin(1/(x - 1)) → 0`，故在 `0` 连续且 `f14 0 = 0`。
右导数 `(1 - cos h)/h² → 1/2`，左导数 `sin(1/(h - 1)) → sin(-1) = -sin 1`；
由 `0 < sin 1 < 1` 可知 `-sin 1 ≠ 1/2`，故左右导数不相等，在 `0` 不可导。
-/

/-- 第 1-4 题中的分段函数 `f14`。 -/
noncomputable def f14 (x : ℝ) : ℝ :=
  if 0 < x then (1 - Real.cos x) / x else x * Real.sin (1 / (x - 1))

/-- 第 1-4 题：`f14` 在 `x = 0` 处连续但不可导。 -/
abbrev p1_4_stmt : Prop :=
  ContinuousAt f14 (0 : ℝ) ∧ ¬ DifferentiableAt ℝ f14 (0 : ℝ)

end

end awesome_exams.ma117.midterm.y2022_fall.p1_4
