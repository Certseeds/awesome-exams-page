module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 2-5 题

题面：曲线 `f(x) = x + x sin(1/x)` 的（所有）渐近线为多少？

答案：仅有斜渐近线 `y = x + 1`。
建模要点（四元合取完整刻画“所有渐近线”）：
1. `x → +∞` 时 `f x - (x + 1) → 0`（斜渐近线 `y = x + 1`）；
2. `x → -∞` 时 `f x - (x + 1) → 0`（负方向同为 `y = x + 1`）；
3. 无水平渐近线：`¬ ∃ L, Tendsto f atTop (𝓝 L)`；
4. 无垂直渐近线：唯一有限间断点 `x = 0` 处 `f x → 0`（可去间断点，而非无穷间断）。
-/

/-- 第 2-5 题：`f x = x + x sin(1/x)` 的全部渐近线仅为斜渐近线 `y = x + 1`。 -/
abbrev p2_5_stmt : Prop :=
  let f : ℝ → ℝ := fun x => x + x * Real.sin (1 / x)
  Filter.Tendsto (fun x => f x - (x + 1)) Filter.atTop (𝓝 0) ∧
  Filter.Tendsto (fun x => f x - (x + 1)) Filter.atBot (𝓝 0) ∧
  (¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (𝓝 L)) ∧
  Filter.Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0)

end

end awesome_exams.ma117.midterm.y2021_fall.p2_5
