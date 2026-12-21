module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_1

@[expose] public section

/-!
# MA127 2020 春 期末 1-1 的给定对象

原题面：极坐标方程 $r=2\sin\theta$（$0\le\theta\le\pi$）表示一个圆心在
$(0,1)$、半径为 $1$ 的圆。
-/

/-- 极坐标平面上参数为 $(r,\theta)$ 的点 $(r\cos\theta,\ r\sin\theta)$。 -/
noncomputable def polarPoint1_1 (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

/-- 题设极坐标方程 $r=2\sin\theta$（$0\le\theta\le\pi$）所描绘出的点集。 -/
noncomputable def polarCurve1_1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    ∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) Real.pi ∧
      p = polarPoint1_1 (2 * Real.sin θ) θ}

/-- 圆心为 $(0,1)$、半径为 $1$ 的圆
$x^2+(y-1)^2=1$。 -/
def circle1_1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1) ^ 2 = 1}

end

end awesome_exams.ma127.final.y2020_spring.p1_1
