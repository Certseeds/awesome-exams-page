module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 2-3 题

题面：若 `f(x) = √(x √(x + √x))`，则 `f'(1) = ?`

官方答案：`11 / 2^{15/4}`，等价于 `11 * 2^{1/4} / 16 = 11 * √(√2) / 16`。
建模要点：在 `x = 1` 处各层根号内均为正，函数可导；
用 `deriv` 陈述导数值。为避免实数分数次幂 `rpow` 的书写，
命题用等价的根式形式 `11 * Real.sqrt (Real.sqrt 2) / 16`。
-/

/-- 第 2-3 题：`f'(1) = 11 * √(√2) / 16`。 -/
abbrev p2_3_stmt : Prop :=
  deriv (fun x : ℝ => Real.sqrt (x * Real.sqrt (x + Real.sqrt x))) 1 =
    11 * Real.sqrt (Real.sqrt 2) / 16

end

end awesome_exams.ma117.midterm.y2022_fall.p2_3
