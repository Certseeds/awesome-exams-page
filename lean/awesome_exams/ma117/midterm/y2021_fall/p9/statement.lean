module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p9

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第九大题

题面：求函数
`f(x) = |sin x + cos x + tan x + cot x + sec x + csc x|`
的全局极小值（即最小值）。

答案：全局最小值为 `2√2 - 1`。
【官方答案笔误说明】官方答案声称“在 `x = π/4` 处取得最小值 `f(π/4) = 2√2 - 1`”有误：
实际上 `f(π/4) = 2 + 3√2 ≈ 6.2426`。
真实最小值 `2√2 - 1 ≈ 1.8284` 在 `sin x + cos x = 1 - √2` 处取得，例如取
`x₀ = Real.arcsin ((1 - Real.sqrt 2) / Real.sqrt 2) - Real.pi / 4`，已数值验证。

建模要点：`tan x = sin x / cos x`，`cot x` 写为 `cos x / sin x`（避免嵌套倒数），
`sec x = 1 / cos x`，`csc x = 1 / sin x`。在 `sin x = 0` 或 `cos x = 0` 的孤立点上，
Lean 全函数除法给出括号内为 `sin + cos + 0 + 0 + 0 + 0` 或类似有界值，其绝对值为 2，
仍严格大于 `2√2 - 1 ≈ 1.8284`，故不影响全局最小值结论。
用 `IsLeast (Set.range f) (2 * Real.sqrt 2 - 1)` 同时表达下界与可达性。
-/

/-- 第九大题：`|sin x + cos x + tan x + cot x + sec x + csc x|` 的全局最小值为 `2√2 - 1`。 -/
abbrev p9_stmt : Prop :=
  IsLeast
    (Set.range (fun x : ℝ =>
      |Real.sin x + Real.cos x + Real.tan x + Real.cos x / Real.sin x +
        1 / Real.cos x + 1 / Real.sin x|))
    (2 * Real.sqrt 2 - 1)

end

end awesome_exams.ma117.midterm.y2021_fall.p9
