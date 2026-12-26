module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p8

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第八大题的定义

题面：求反常积分 $\displaystyle\int_0^{+\infty} e^{-x}\cdot\frac{1-\cos x}{x}\,dx$ 的值。

建模说明：
- 被积函数定义为 `g x = Real.exp (-x) * (1 - Real.cos x) / x`。
- 在 $x = 0$ 处原表达式为 $0/0$，是可去奇点（极限为 $0$）。
  Lean 中实数除法规定 `/ 0 = 0`，故 `g 0 = 0`；单点取值不影响 Lebesgue 区间积分。
- 对 $x > 0$，有 $g(x) \ge 0$，且该反常积分绝对收敛，精确值为 $\frac{1}{2}\ln 2$。
-/

/-- 被积函数 $g(x) = e^{-x}\dfrac{1-\cos x}{x}$；$x=0$ 为可去奇点（Lean 中 `g 0 = 0`），单点定义不影响积分。 -/
noncomputable def g (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 - Real.cos x) / x

end

end awesome_exams.ma203a.final.y2022_fall_a.p8
