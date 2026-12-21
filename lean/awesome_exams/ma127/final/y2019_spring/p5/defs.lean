module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p5

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 第 5 题（三重积分坐标变换）的给定对象

区域
$$D=\left\{(x,y,z):\ \sqrt{x^2+y^2}\le z\le\sqrt{1-x^2-y^2}\right\}.$$
两曲面交于 $x^2+y^2=1/2$，$z=1/\sqrt2$；$D$ 是圆锥面之上、上半球面
之下的区域（由 $\sqrt{x^2+y^2}\le\sqrt{1-x^2-y^2}$ 自动导出 $x^2+y^2\le1/2$）。

对任意连续被积函数 $f(x,y,z)$，在区域 $D$ 上的三重积分在三种坐标系下分别写为：
- 直角坐标（体积测度下的集合积分）`cartesian5 f`；
- 柱坐标 `cylindrical5 f`：
  $$\int_0^{2\pi}\int_0^{\sqrt2/2}\int_r^{\sqrt{1-r^2}}
    f(r\cos\theta,r\sin\theta,z)\,r\,dz\,dr\,d\theta;$$
- 球坐标 `spherical5 f`（$x=\rho\sin\varphi\cos\theta,\ y=\rho\sin\varphi\sin\theta,\
  z=\rho\cos\varphi$）：
  $$\int_0^{2\pi}\int_0^{\pi/4}\int_0^1
    f(\rho\sin\varphi\cos\theta,\rho\sin\varphi\sin\theta,\rho\cos\varphi)
    \rho^2\sin\varphi\,d\rho\,d\varphi\,d\theta.$$

题面的具体被积函数为 `integrand5 x y z = x + z`。
-/

/-- 三维点 $(x,y,z)$，坐标分别取 `p.1.1`, `p.1.2`, `p.2`。 -/
abbrev Point5 := (ℝ × ℝ) × ℝ

/-- 第 5 题的积分区域 $D$（圆锥面之上、单位上半球面之下）。 -/
def region5 : Set Point5 :=
  {p | Real.sqrt ((p.1.1) ^ 2 + (p.1.2) ^ 2) ≤ p.2 ∧
    p.2 ≤ Real.sqrt (1 - (p.1.1) ^ 2 - (p.1.2) ^ 2)}

/-- 一般被积函数 $f(x,y,z)$ 在区域 `region5` 上的直角坐标三重积分 $\iiint_D f\,dV$。 -/
noncomputable def cartesian5 (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in region5, f p.1.1 p.1.2 p.2

/-- 一般被积函数 $f(x,y,z)$ 在柱坐标下的累次积分（含雅可比因子 $r$）。 -/
noncomputable def cylindrical5 (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..(Real.sqrt 2 / 2),
      ∫ z in r..Real.sqrt (1 - r ^ 2),
        f (r * Real.cos θ) (r * Real.sin θ) z * r

/-- 一般被积函数 $f(x,y,z)$ 在球坐标下的累次积分（含雅可比因子 $\rho^2\sin\varphi$）。 -/
noncomputable def spherical5 (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ φ in (0 : ℝ)..(Real.pi / 4),
      ∫ ρ in (0 : ℝ)..1,
        f (ρ * Real.sin φ * Real.cos θ) (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ) *
          (ρ ^ 2 * Real.sin φ)

/-- 第 5 题原题面的具体被积函数 $(x,y,z)\mapsto x+z$。 -/
def integrand5 (x _y z : ℝ) : ℝ :=
  x + z

end

end awesome_exams.ma127.final.y2019_spring.p5
