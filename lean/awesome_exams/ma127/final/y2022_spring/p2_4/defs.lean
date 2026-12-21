module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-4 的给定对象

题面：向量场
$$\mathbf F=(z+e^{\sin y})\mathbf i+(\cos z-y)\mathbf j
       +(2z+\ln(1+y^2))\mathbf k.$$
$D$ 为上半球体 $0\le z\le\sqrt{a^2-x^2-y^2}$（$a\ge0$），$S$ 为区域 $D$ 的边界，
求 $\mathbf F$ 穿过 $S$ 的外侧通量 $\iint_S\mathbf F\cdot\mathbf n\,d\sigma$。

建模口径：$D$ 是实心上半球（满足 $x^2+y^2+z^2\le a^2$ 且 $z\ge0$），
其边界 $S$ 由上半球面与底面圆盘 $z=0$ 组成。外法向通量按标准曲面积分定义：

- 上半球面用球坐标
  $\mathbf r(\theta,\phi)=(a\sin\phi\cos\theta,\ a\sin\phi\sin\theta,\ a\cos\phi)$，
  $\theta\in[0,2\pi]$，$\phi\in[0,\pi/2]$，外法向单位向量
  $\mathbf n=(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$，
  面积元 $d\sigma=a^2\sin\phi\,d\phi\,d\theta$；
- 底面圆盘 $z=0$ 用极坐标 $(r\cos\theta,r\sin\theta,0)$，
  外法向 $(0,0,-1)$，面积元 $r\,dr\,d\theta$。

`flux24 a` 为这两部分通量之和。由散度定理
$\nabla\cdot\mathbf F=1$，其值等于上半球的体积。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 第 2-4 题的向量场 $\mathbf F(p_0,p_1,p_2)$。 -/
noncomputable def vecF24 (p : P3) : P3 :=
  ![p 2 + Real.exp (Real.sin (p 1)),
    Real.cos (p 2) - p 1,
    2 * p 2 + Real.log (1 + p 1 ^ 2)]

/-- 三维向量内积 $u\cdot v=\sum_{i=0}^2 u_i v_i$。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 上半球面的球坐标参数点。 -/
noncomputable def spherePoint24 (a θ φ : ℝ) : P3 :=
  ![a * Real.sin φ * Real.cos θ,
    a * Real.sin φ * Real.sin θ,
    a * Real.cos φ]

/-- 上半球面向外的单位法向量。 -/
noncomputable def sphereNormal24 (θ φ : ℝ) : P3 :=
  ![Real.sin φ * Real.cos θ,
    Real.sin φ * Real.sin θ,
    Real.cos φ]

/-- 底面圆盘的极坐标参数点 $(r\cos\theta,r\sin\theta,0)$。 -/
noncomputable def diskPoint24 (r θ : ℝ) : P3 :=
  ![r * Real.cos θ, r * Real.sin θ, 0]

/-- 底面圆盘向外的单位法向量 $(0,0,-1)$。 -/
def baseNormal24 : P3 :=
  ![0, 0, -1]

/-- 上半球面上的通量
$\iint_{\text{cap}}\mathbf F\cdot\mathbf n\,d\sigma$。 -/
noncomputable def fluxCap24 (a : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      dot3 (vecF24 (spherePoint24 a θ φ)) (sphereNormal24 θ φ) *
        a ^ 2 * Real.sin φ

/-- 底面圆盘上的通量
$\iint_{\text{base}}\mathbf F\cdot\mathbf n\,d\sigma$。 -/
noncomputable def fluxBase24 (a : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..a,
      dot3 (vecF24 (diskPoint24 r θ)) baseNormal24 * r

/-- 向量场穿过 $D$ 的边界 $S$ 的外侧总通量。 -/
noncomputable def flux24 (a : ℝ) : ℝ :=
  fluxCap24 a + fluxBase24 a

end

end awesome_exams.ma127.final.y2022_spring.p2_4
