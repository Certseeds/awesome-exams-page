module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.EReal.Inv

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p6

@[expose] public section

/-!
# MA102a 2025 春 期中 第六大题的给定对象

原题面：二元函数 $f(x, y)$ 定义为：
$f(0,0)=0$；if $x^2 + y^2 > 0$，$f(x, y) = e^{\frac{1}{x^2+y^2}}$。
请判断 $f(x, y)$ 在 $(0,0)$ 处是否可微，并说明你的理由。

重要备注（忠实题面）：
- 题面指数确实是正指数 $+\frac{1}{x^2+y^2}$，不是 $-\frac{1}{x^2+y^2}$。
- 若原意为负指数，则 $f$ 在原点连续、可微且全微分为 $0$，结论相反。
- 按正指数原式，沿 $x$ 轴 $y=0$ 有 $f(x,0) = e^{1/x^2} \to +\infty$（$x \to 0$），
  故 $f$ 在原点不连续，从而不可微。
- 条件 $x^2 + y^2 > 0$ 在实数域中等价于 $(x, y) \neq (0, 0)$，故用 `if p = (0, 0)` 分支。
-/

/-- 题面函数 $f$：原点取 $0$，其余点取 $\exp(1/(x^2+y^2))$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else Real.exp (1 / (p.1 ^ 2 + p.2 ^ 2))

end

end awesome_exams.ma102a.midterm.y2025_spring.p6
