module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p4

@[expose] public section

/-!
# MA102a 2025 春 期中 第四大题的给定对象

题面：设 $F(x, y)=y^{2}+x+\sin (x y)$。
试证明 $F(x,y)=0$ 在 $(0,0)$ 附近存在隐函数解 $x=x(y)$，并求 $x^{\prime}(0)$。

建模说明：
- `F p` 中点对 `p : ℝ × ℝ` 的 `p.1` 表示 $x$、`p.2` 表示 $y$，
  即 $F(p)=p.2^2+p.1+\sin(p.1\,p.2)$。
- `F (0, 0) = 0`，且对 $x$ 的偏导 $F_x(0,0)=1+\cos 0=1\neq 0$，
  对 $y$ 的偏导 $F_y(0,0)=0$，故隐函数 $x=x(y)$ 满足 $x(0)=0$、$x'(0)=-F_y/F_x=0$。
-/

/-- 二元函数 $F(x,y)=y^2+x+\sin(xy)$，其中 `p.1` 为 $x$、`p.2` 为 $y$。 -/
noncomputable def F (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 + p.1 + Real.sin (p.1 * p.2)

end

end awesome_exams.ma102a.midterm.y2025_spring.p4
