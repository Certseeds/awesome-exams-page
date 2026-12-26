module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_1

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 1-1 题

题面：下列函数中在 `x = 0` 处可导的是哪一个？
选项：
(A) `|x| * √(sin x + 2)`；
(B) `|x| + √(sin x + 2)`；
(C) `|x| * sin x`；
(D) `|x| + sin x`。

正确选项为 (C)。
建模要点：把“唯一在 `0` 可导的是 C”写成四项合取：
C 在 `0` 可导，而 A、B、D 在 `0` 均不可导。
其中 `sin x + 2 > 0` 恒成立，故 `Real.sqrt (sin x + 2)` 在 `0` 附近光滑；
A、B 因 `|x|` 因子在 `0` 不可导（差商左右极限为 `±√2` 与 `±1` 的差异），
D 因 `|x|` 在 `0` 不可导（差商左右极限分别为 `1` 和 `-1`）。
-/

/-- 第 1-1 题：在 `x = 0` 处可导的函数恰为 (C) `|x| * sin x`。 -/
abbrev p1_1_stmt : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin x) 0 ∧
  ¬ DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sqrt (Real.sin x + 2)) 0 ∧
  ¬ DifferentiableAt ℝ (fun x : ℝ => |x| + Real.sqrt (Real.sin x + 2)) 0 ∧
  ¬ DifferentiableAt ℝ (fun x : ℝ => |x| + Real.sin x) 0

end

end awesome_exams.ma117.midterm.y2022_fall.p1_1
