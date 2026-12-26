module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_1

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 2-1 题

题面：求极限
`lim_{n→∞} (1/n)(sin(π/n) + sin(2π/n) + ... + sin(nπ/n))`。

答案：`2/π`。
建模要点：写成黎曼和 `(1/n) Σ_{k ∈ Icc 1 n} sin(k π / n)`；
这是 `∫₀¹ sin(π x) dx = 2/π` 的右端点黎曼和（最后一项 `sin π = 0` 与原式一致）。
-/

/-- 第 2-1 题：黎曼和极限为 `2/π`。 -/
abbrev p2_1_stmt : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ)))
    Filter.atTop (𝓝 (2 / Real.pi))

end

end awesome_exams.ma117.midterm.y2022_fall.p2_1
