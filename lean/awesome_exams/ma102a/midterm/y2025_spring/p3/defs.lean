module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p3

@[expose] public section

/-!
# MA102a 2025 春 期中 第三大题的给定对象

题面：求曲线 $x=a \cos t, y=a \sin t, z=t^{2}$ 的曲率 ( $a$ 是常数)。

建模说明：
- `curve3 a t` 为 $\mathbf r(t)=(a\cos t,a\sin t,t^2)$。
- `tangent3 a t` 为 $\mathbf r'(t)=(-a\sin t,a\cos t,2t)$。
- `secondTangent3 a t` 为 $\mathbf r''(t)=(-a\cos t,-a\sin t,2)$。
- `curvature3 a t` 按标准公式 $\|\mathbf r'\times\mathbf r''\|/\|\mathbf r'\|^3$ 定义。
- 当 $a\neq 0$ 时，$\kappa(t)=\dfrac{|a|\sqrt{a^2+4+4t^2}}{(\sqrt{a^2+4t^2})^3}$
  （对 $a>0$ 与 $a<0$ 均成立，分母恒正）。
-/

/-- 三维坐标向量的叉积（`ℝ × ℝ × ℝ` 即 `ℝ × (ℝ × ℝ)`）。 -/
def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1)

/-- 三维欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def norm3 (u : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)

/-- 空间曲线 $\mathbf r(t)=(a\cos t,a\sin t,t^2)$。 -/
noncomputable def curve3 (a t : ℝ) : ℝ × ℝ × ℝ :=
  (a * Real.cos t, a * Real.sin t, t ^ 2)

/-- 一阶导（切向量）$\mathbf r'(t)=(-a\sin t,a\cos t,2t)$。 -/
noncomputable def tangent3 (a t : ℝ) : ℝ × ℝ × ℝ :=
  (-(a * Real.sin t), a * Real.cos t, 2 * t)

/-- 二阶导向量 $\mathbf r''(t)=(-a\cos t,-a\sin t,2)$。 -/
noncomputable def secondTangent3 (a t : ℝ) : ℝ × ℝ × ℝ :=
  (-(a * Real.cos t), -(a * Real.sin t), 2)

/-- 曲率 $\kappa(t)=\|\mathbf r'(t)\times\mathbf r''(t)\|/\|\mathbf r'(t)\|^3$。 -/
noncomputable def curvature3 (a t : ℝ) : ℝ :=
  norm3 (cross3 (tangent3 a t) (secondTangent3 a t)) / (norm3 (tangent3 a t)) ^ 3

end

end awesome_exams.ma102a.midterm.y2025_spring.p3
