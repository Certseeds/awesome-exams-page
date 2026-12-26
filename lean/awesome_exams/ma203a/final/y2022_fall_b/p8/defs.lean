module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p8

@[expose] public section

/-!
# MA203a 2022 秋 期末 B 卷 第八大题的定义

题面：求反常积分 $\int_{0}^{+\infty} e^{-x} \cdot \frac{\sin x}{x} dx$ 的值。
-/

/-- 被积函数 $g(x) = e^{-x}\frac{\sin x}{x}$，按题面字面定义。
注意：在 $x = 0$ 处 Lean 中实数除法 `0 / 0 = 0`，故 `g 0 = 0`；
而原式在可去奇点 $x = 0$ 处的连续延拓值为 $\lim_{x \to 0} e^{-x}\frac{\sin x}{x} = 1$。
两者仅在单点 $\{0\}$ 不同，差集测度为零，不影响任何区间积分
（可用 `integral_congr_ae` 或 `MeasureTheory.integral_congr_ae` 处理）。 -/
noncomputable def g (x : ℝ) : ℝ := Real.exp (-x) * Real.sin x / x

end

end awesome_exams.ma203a.final.y2022_fall_b.p8
