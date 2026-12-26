module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 2-3 题

题面：若 `f(x) = √(x √(sin x))`，则 `f'(x) = ?`

官方答案：`f'(x) = (2 sin x + x cos x) / (4 √(x sin x √(sin x)))`。
建模要点：添加条件 `0 < x` 且 `0 < Real.sin x`，确保两层根号内部严格为正，
链式法则求导时分母非零；已用数值求导核对官方表达式正确。
-/

/-- 第 2-3 题：在 `x > 0` 且 `sin x > 0` 处 `√(x √(sin x))` 的导数值公式。 -/
abbrev p2_3_stmt : Prop :=
  ∀ x : ℝ, 0 < x → 0 < Real.sin x →
    HasDerivAt (fun t => Real.sqrt (t * Real.sqrt (Real.sin t)))
      ((2 * Real.sin x + x * Real.cos x) /
        (4 * Real.sqrt (x * Real.sin x * Real.sqrt (Real.sin x)))) x

end

end awesome_exams.ma117.midterm.y2021_fall.p2_3
