module

public import awesome_exams.ma127.midterm.y2024_spring.p3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p3

@[expose] public section

/-!
# MA127 2024 春 期中 第三题

原题面：有参数曲线
$\{x(t)=\sin t,\ y(t)=\cos^2t,\ z(t)=\cos t\}$，
$0\le t\le\pi/2$，找其上面的一个点，使点的坐标满足条件：
its tangent line is parallel to the plane $x+z=0$。

答案：点为
$\left(\frac{\sqrt2}{2},\ \frac12,\ \frac{\sqrt2}{2}\right)$
（$t=\frac\pi4$）。切向量
$\mathbf r'(t)=(\cos t,-2\cos t\sin t,-\sin t)$，切线平行于平面
$x+z=0\iff\mathbf r'(t)\cdot(1,0,1)=\cos t-\sin t=0$；
在 $[0,\frac\pi2]$ 上等价于 $t=\frac\pi4$。

形式化约定：
- `r3` 见 `defs.lean`；
- 命题断言：对 $t\in[0,\pi/2]$，切线方向与平面法向量 $(1,0,1)$
  正交（即 `deriv r3 t 0 + deriv r3 t 2 = 0`）当且仅当 $t=\pi/4$；
  并给出该点坐标 `r3 (π/4)`。
-/

/-- 第 3 题：参数曲线上切线平行于平面 $x+z=0$ 的点为
$(\sqrt2/2,1/2,\sqrt2/2)$，对应参数 $t=\pi/4$。 -/
abbrev p3_stmt : Prop :=
  (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
    (deriv r3 t 0 + deriv r3 t 2 = 0 ↔ t = Real.pi / 4)) ∧
  r3 (Real.pi / 4) = ![Real.sqrt 2 / 2, 1 / 2, Real.sqrt 2 / 2]

end

end awesome_exams.ma127.midterm.y2024_spring.p3
