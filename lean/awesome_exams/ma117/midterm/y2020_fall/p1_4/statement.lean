module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_4

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 1-4 题

题面：下列哪个函数在 `x = 0` 处不可导？
A: `|x| * sin |x|`；B: `|x| * sin √|x|`；C: `cos |x|`；D: `cos √|x|`。

答案：D。A 化简即 `x * sin x` 型（`|x| * sin |x|` 在 0 附近等于 `x * sin x`），B、C 在 0 可导；
D 在 0 处差商趋于 `±∞`（`cos √|x| - 1 ~ -|x|/2`，差商 `~ -sgn(x)/2` 左右极限不同）。
-/

/-- 第 1-4 题：A、B、C 在 `0` 可导，D 在 `0` 不可导。 -/
abbrev p1_4_stmt : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin |x|) 0 ∧
  DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin (Real.sqrt |x|)) 0 ∧
  DifferentiableAt ℝ (fun x : ℝ => Real.cos |x|) 0 ∧
  ¬ DifferentiableAt ℝ (fun x : ℝ => Real.cos (Real.sqrt |x|)) 0

end

end awesome_exams.ma117.midterm.y2020_fall.p1_4
