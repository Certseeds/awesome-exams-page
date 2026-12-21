module

public import awesome_exams.ma127.final.y2025_spring.p3.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p3

@[expose] public section

/-!
# MA127 2025 春 期末 第三题

题面：曲线 $C$ 由参数方程 $x=t-\sin t,\ y=1-\cos t$ 定义。
(1) 求曲线 $C$ 在 $t=\frac{\pi}{3}$ 对应点处的切线方程；
(2) 求 $\frac{d^2y}{dx^2}$。

独立核算：
$$\frac{dy}{dx}=\frac{\sin t}{1-\cos t},\qquad
  \frac{d^2y}{dx^2}
 =\frac{\frac{d}{dt}\left(\frac{\sin t}{1-\cos t}\right)}{1-\cos t}
 =\frac{\frac{-1}{1-\cos t}}{1-\cos t}
 =-\frac{1}{(1-\cos t)^2}.$$
当 $t=\frac{\pi}{3}$ 时，
$$x=\frac{\pi}{3}-\frac{\sqrt3}{2},\qquad y=\frac12,\qquad
  \frac{dy}{dx}=\sqrt3,$$
故切线方程为
$$y-\frac12=\sqrt3\left(x-\frac{\pi}{3}+\frac{\sqrt3}{2}\right)
 \iff \sqrt3\,x-y=\frac{\pi}{\sqrt3}-2.$$
（参考答案给出的切线与二阶导数（对非尖点 $t$，即 $1-\cos t\ne0$）
均经核算一致；$t=2k\pi$ 为尖点，此时 $x'(t)=0$。）
-/

/-- 3-1 题：$t=\pi/3$ 对应点为
$(\pi/3-\sqrt3/2,\ 1/2)$，斜率为 $\sqrt3$，切线方程为
$\sqrt3\,x-y=\pi/\sqrt3-2$。 -/
abbrev p3_1_stmt : Prop :=
  x3 (Real.pi / 3) = Real.pi / 3 - Real.sqrt 3 / 2 ∧
    y3 (Real.pi / 3) = (1 : ℝ) / 2 ∧
      dyDx3 (Real.pi / 3) = Real.sqrt 3 ∧
        ∀ q : ℝ × ℝ,
          q ∈ tangentLine3 (Real.pi / 3) ↔
            Real.sqrt 3 * q.1 - q.2 = Real.pi / Real.sqrt 3 - 2

/-- 3-2 题：在非尖点 $1-\cos t\ne0$ 处，
$\dfrac{d^2y}{dx^2}=-\dfrac{1}{(1-\cos t)^2}$。 -/
abbrev p3_2_stmt : Prop :=
  ∀ t : ℝ, 1 - Real.cos t ≠ 0 →
    d2yDx23 t = -1 / (1 - Real.cos t) ^ 2

/-- 第三题：两小问的合取。 -/
abbrev p3_stmt : Prop :=
  p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma127.final.y2025_spring.p3
