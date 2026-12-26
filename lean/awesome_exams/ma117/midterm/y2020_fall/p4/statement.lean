module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p4

@[expose] public section

/-!
# 2020 秋 MA117 期中 第四大题（计算定积分）
-/

/-- 第 4-1 题：`∫₀^{2π} |sin²x - cos²x| dx = 4`（被积函数即 `|cos(2x)|`，周期为 `π/2` 对称分段）。 -/
abbrev p4_1_stmt : Prop :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.sin x ^ 2 - Real.cos x ^ 2| = 4

/-- 第 4-2 题：`∫₀¹ (x + 2) * √(1 - x²) dx = 1/3 + π/2`。 -/
abbrev p4_2_stmt : Prop :=
  ∫ x in (0 : ℝ)..1, (x + 2) * Real.sqrt (1 - x ^ 2) = 1 / 3 + Real.pi / 2

end

end awesome_exams.ma117.midterm.y2020_fall.p4
