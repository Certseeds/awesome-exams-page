module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p6

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第六大题的定义

题面：证明反常积分 $\displaystyle\int_0^{+\infty} \frac{\arctan x \cdot \sin^3 x}{x+1}\,dx$ 收敛。

建模说明：
- 被积函数定义为 `g x = Real.arctan x * (Real.sin x)^3 / (x + 1)`。
  在 $[0, +\infty)$ 上分母 $x + 1 \ge 1$，无奇点，`g` 连续；
  且该积分仅为条件收敛而非绝对收敛，故收敛性不能用 `MeasureTheory.IntegrableOn` 刻画，
  而应在命题中用有限区间积分 `∫ x in (0:ℝ)..R, g x` 当 `R → ∞` 时收敛到有限极限来刻画。
-/

/-- 被积函数 $g(x) = \dfrac{\arctan x \cdot \sin^3 x}{x+1}$。 -/
noncomputable def g (x : ℝ) : ℝ :=
  Real.arctan x * (Real.sin x) ^ 3 / (x + 1)

end

end awesome_exams.ma203a.final.y2022_fall_a.p6
