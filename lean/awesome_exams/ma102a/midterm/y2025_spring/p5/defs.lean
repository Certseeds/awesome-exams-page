module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p5

@[expose] public section

/-!
# MA102a 2025 春 期中 第五大题的给定对象

原题面：椭球面的参数方程为
$x = a \sin \theta \cos \varphi$, $y = b \sin \theta \sin \varphi$, $z = c \cos \theta$,
其中 $a > 0, b > 0, c > 0$ 是常数，$\theta \in [0, \pi], \varphi \in [0, 2\pi)$。
- 5-1：求椭球面的第一基本量。
- 5-2：求椭球面在 $\theta = \frac{\pi}{4}, \varphi = \frac{\pi}{4}$ 处的切平面方程。

建模说明（三维向量用 `ℝ × ℝ × ℝ` 即 `ℝ × (ℝ × ℝ)` 表示）：
- `dot3 u v` 为三维点积 $u \cdot v$。
- `rEll a b c θ φ` 为参数化向量 $\mathbf r(\theta, \varphi)$。
- `rTheta a b c θ φ` 为 $\mathbf r_\theta$，分量对 `θ` 的偏导。
- `rPhi a b c θ φ` 为 $\mathbf r_\varphi$，分量对 `φ` 的偏导。
- `implicitEllipsoid a b c` 为隐式椭球面 $\frac{x^2}{a^2} + \frac{y^2}{b^2} + \frac{z^2}{c^2} = 1$。
- `gradTangentPlane a b c p0` 为隐式曲面 $F = 1$ 在点 `p0` 处的梯度点法式切平面：
  $\frac{x_0}{a^2}(x - x_0) + \frac{y_0}{b^2}(y - y_0) + \frac{z_0}{c^2}(z - z_0) = 0$。
-/

/-- 三维向量的数量积（点积）。 -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- 椭球面参数方程 $\mathbf r(\theta, \varphi)$。 -/
noncomputable def rEll (a b c θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (a * Real.sin θ * Real.cos φ, b * Real.sin θ * Real.sin φ, c * Real.cos θ)

/-- 参数曲面对 $\theta$ 的偏导向量 $\mathbf r_\theta$。 -/
noncomputable def rTheta (a b c θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (a * Real.cos θ * Real.cos φ, b * Real.cos θ * Real.sin φ, -(c * Real.sin θ))

/-- 参数曲面对 $\varphi$ 的偏导向量 $\mathbf r_\varphi$。 -/
noncomputable def rPhi (a b _c θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (-(a * Real.sin θ * Real.sin φ), b * Real.sin θ * Real.cos φ, 0)

/-- 隐式椭球面点集 $\{(x,y,z) \mid x^2/a^2 + y^2/b^2 + z^2/c^2 = 1\}$。 -/
def implicitEllipsoid (a b c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 + p.2.2 ^ 2 / c ^ 2 = 1}

/-- 隐式椭球面在点 `p0` 处的梯度点法式切平面点集。 -/
def gradTangentPlane (a b c : ℝ) (p0 : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ |
    (p0.1 / a ^ 2) * (p.1 - p0.1) +
      (p0.2.1 / b ^ 2) * (p.2.1 - p0.2.1) +
      (p0.2.2 / c ^ 2) * (p.2.2 - p0.2.2) = 0}

end

end awesome_exams.ma102a.midterm.y2025_spring.p5
