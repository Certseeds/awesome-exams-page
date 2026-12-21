module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p12

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 第 12 题（散度定理求通量）的给定对象

向量场
$$\mathbf F=(6x+y)\,\mathbf i-(x+z)\,\mathbf j+4yz\,\mathbf k.$$
区域 $D$ 为第一卦限中由锥面 $z=\sqrt{x^2+y^2}$、柱面 $x^2+y^2=1$
及坐标平面围成的立体；按题面积分次序（并与散度定理核算一致），
$$D=\{(x,y,z):x\ge0,\ y\ge0,\ x^2+y^2\le1,\
  0\le z\le\sqrt{x^2+y^2}\}.$$
其边界由五块参数曲面组成（定向均为外法向）：
1. 锥面 $z=r$（$0\le r\le1,\ 0\le\theta\le\pi/2$），
   外法向面积元 $r_r\times r_\theta=(-r\cos\theta,-r\sin\theta,r)$；
2. 柱面 $r=1$（$0\le\theta\le\pi/2,\ 0\le z\le1$），
   外法向面积元 $r_\theta\times r_z=(\cos\theta,\sin\theta,0)$；
3. 底面 $z=0$ 的四分之一圆盘（$0\le r\le1,\ 0\le\theta\le\pi/2$），
   外法向面积元 $r_\theta\times r_r=(0,0,-r)$；
4. 平面 $y=0$（$0\le x\le1,\ 0\le z\le x$），外法向 $(0,-1,0)$；
5. 平面 $x=0$（$0\le y\le1,\ 0\le z\le y$），外法向 $(-1,0,0)$。

有向面积元均由参数偏导叉积定义，通量为向量场与有向面积元的点积在
参数域上的迭代积分之和，记为 `flux12`。
-/

/-- $\mathbb R^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 12 题向量场
$\mathbf F=(6x+y,\ -(x+z),\ 4yz)$。 -/
def vecField12 (p : Point3) : Point3 :=
  ![6 * p 0 + p 1, -(p 0 + p 2), 4 * p 1 * p 2]

/-- 锥面参数化 $r(r,\theta)=(r\cos\theta,r\sin\theta,r)$。 -/
noncomputable def conePatch12 (r θ : ℝ) : Point3 :=
  ![r * Real.cos θ, r * Real.sin θ, r]

/-- 柱面参数化 $r(\theta,z)=(\cos\theta,\sin\theta,z)$。 -/
noncomputable def cylinderPatch12 (θ z : ℝ) : Point3 :=
  ![Real.cos θ, Real.sin θ, z]

/-- 底面 $z=0$ 四分之一圆盘参数化
$r(r,\theta)=(r\cos\theta,r\sin\theta,0)$。 -/
noncomputable def bottomPatch12 (r θ : ℝ) : Point3 :=
  ![r * Real.cos θ, r * Real.sin θ, 0]

/-- 平面 $y=0$ 参数化 $r(x,z)=(x,0,z)$。 -/
noncomputable def planeYPatch12 (x z : ℝ) : Point3 :=
  ![x, 0, z]

/-- 平面 $x=0$ 参数化 $r(y,z)=(0,y,z)$。 -/
noncomputable def planeXPatch12 (y z : ℝ) : Point3 :=
  ![0, y, z]

/-- 参数曲面 $p:\mathbb R^2\to\mathbb R^3$ 对第一个参数的偏导。 -/
noncomputable def partialFirst12 (p : ℝ → ℝ → Point3) (u v : ℝ) : Point3 :=
  fun i => deriv (fun s : ℝ => p s v i) u

/-- 参数曲面 $p:\mathbb R^2\to\mathbb R^3$ 对第二个参数的偏导。 -/
noncomputable def partialSecond12 (p : ℝ → ℝ → Point3) (u v : ℝ) : Point3 :=
  fun i => deriv (fun s : ℝ => p u s i) v

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross12 (u v : Point3) : Point3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot12 (u v : Point3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 锥面（向外定向）通量积分。 -/
noncomputable def coneFlux12 : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ∫ r in (0 : ℝ)..1,
      dot12 (vecField12 (conePatch12 r θ))
        (cross12 (partialFirst12 conePatch12 r θ)
          (partialSecond12 conePatch12 r θ))

/-- 柱面（向外定向）通量积分。 -/
noncomputable def cylinderFlux12 : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ∫ z in (0 : ℝ)..1,
      dot12 (vecField12 (cylinderPatch12 θ z))
        (cross12 (partialFirst12 cylinderPatch12 θ z)
          (partialSecond12 cylinderPatch12 θ z))

/-- 底面 $z=0$（向下外法向）通量积分。 -/
noncomputable def bottomFlux12 : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ∫ r in (0 : ℝ)..1,
      dot12 (vecField12 (bottomPatch12 r θ))
        (cross12 (partialSecond12 bottomPatch12 r θ)
          (partialFirst12 bottomPatch12 r θ))

/-- 平面 $y=0$（外法向 $(0,-1,0)$）通量积分。 -/
noncomputable def planeYFlux12 : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ z in (0 : ℝ)..x,
      dot12 (vecField12 (planeYPatch12 x z))
        (cross12 (partialFirst12 planeYPatch12 x z)
          (partialSecond12 planeYPatch12 x z))

/-- 平面 $x=0$（外法向 $(-1,0,0)$）通量积分。 -/
noncomputable def planeXFlux12 : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ∫ z in (0 : ℝ)..y,
      dot12 (vecField12 (planeXPatch12 y z))
        (cross12 (partialSecond12 planeXPatch12 y z)
          (partialFirst12 planeXPatch12 y z))

/-- 第 12 题 $\mathbf F$ 穿过 $\partial D$ 的向外通量：
五块边界曲面通量之和。 -/
noncomputable def flux12 : ℝ :=
  coneFlux12 + cylinderFlux12 + bottomFlux12 + planeYFlux12 + planeXFlux12

end

end awesome_exams.ma127.final.y2019_spring.p12
