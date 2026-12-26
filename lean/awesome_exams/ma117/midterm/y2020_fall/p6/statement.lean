module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p6

@[expose] public section

/-!
# 2020 秋 MA117 期中 第六大题
-/

/-- 第 6-1 题：当 `x > 0` 时，`y(x) = ∫₁^{1+2x} √(t² - 1) dt` 的导数为 `2 * √((1+2x)² - 1)`。
`x > 0` 保证积分上限 `1 + 2x > 1`，被积函数在积分区间上连续。 -/
abbrev p6_1_stmt : Prop :=
  ∀ x : ℝ, x > 0 →
    HasDerivAt (fun x : ℝ => ∫ t in (1 : ℝ)..(1 + 2 * x), Real.sqrt (t ^ 2 - 1))
      (2 * Real.sqrt ((1 + 2 * x) ^ 2 - 1)) x

/-- 第 6-2 题：曲线 `x² - y² = 9` 在点 `(5, -4)` 处的切线斜率为 `-5/4`，
切线方程为 `y = -5/4 * x + 9/4`（即 `5x + 4y = 9`，过点 `(5, -4)`）。
通过对局部满足曲线方程的可微隐函数求导刻画切线斜率。
（第二合取项显式标注 `(-4 : ℝ)`；若不标注，Lean 会把无类型约束的
`-5 / 4 * 5 + 9 / 4` 推断为 `ℤ` 的截断除法，得 `-4 = -8` 为假。） -/
abbrev p6_2_stmt : Prop :=
  ∀ (y : ℝ → ℝ) (y' : ℝ),
    y 5 = -4 →
      HasDerivAt y y' 5 →
      (∀ x ∈ Set.Ioo (4 : ℝ) 6, x ^ 2 - (y x) ^ 2 = 9) →
      y' = -5 / 4 ∧ (-4 : ℝ) = -5 / 4 * 5 + 9 / 4

end

end awesome_exams.ma117.midterm.y2020_fall.p6
