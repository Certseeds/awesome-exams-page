module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p11

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）11 的给定对象

向量场
$$F=xy\,i+(y^2+e^{xz^2})\,j+\sin(xy)\,k,$$
以及由抛物柱面 $z=1-x^2$ 与平面 $z=0,\ y=0,\ y+z=2$ 围成的三维区域
$$D=\{(x,y,z):0\le z\le1-x^2,\ 0\le y\le2-z\}.$$

- `region11` 直接定义为 `Fin 3 → ℝ` 上的三维闭区域 $D$；
- `divF11` 按标准定义由各分量的偏导数之和给出；
- `boundaryFlux11` 定义为 $F$ 穿过 $\partial D$ 四片边界曲面的向外通量之和，
  每片均以参数曲面的偏导叉积定义外法向量面积元：
  1. 底面 $z=0$（$x\in[-1,1],\,y\in[0,2]$），外法向 $(0,0,-1)$；
  2. 顶面 $z=1-x^2$（$x\in[-1,1],\,y\in[0,2-(1-x^2)]$），外法向 $(2x,0,1)$；
  3. 侧面 $y=0$（$x\in[-1,1],\,z\in[0,1-x^2]$），外法向 $(0,-1,0)$；
  4. 斜面 $y=2-z$（$x\in[-1,1],\,z\in[0,1-x^2]$），外法向 $(0,1,1)$。
-/

/-- $\mathbb R^3$ 中的点/向量，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross3 (u v : P3) : P3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- 向量场 $F=(xy,\ y^2+e^{xz^2},\ \sin(xy))$。 -/
noncomputable def vecField11 (p : P3) : P3 :=
  ![p 0 * p 1,
    p 1 ^ 2 + Real.exp (p 0 * (p 2) ^ 2),
    Real.sin (p 0 * p 1)]

/-- 函数 $f$ 沿第 $i$ 个坐标方向在点 $p$ 处的偏导数。 -/
noncomputable def partial11 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun s : ℝ => f (Function.update p i s)) (p i)

/-- 向量场 $F$ 的散度 $\nabla\cdot F$。 -/
noncomputable def divF11 (p : P3) : ℝ :=
  partial11 (fun q => vecField11 q 0) 0 p +
    partial11 (fun q => vecField11 q 1) 1 p +
      partial11 (fun q => vecField11 q 2) 2 p

/-- 由 $z=1-x^2$、$z=0$、$y=0$、$y+z=2$ 围成的三维区域 $D$。 -/
def region11 : Set P3 :=
  {p : P3 |
    0 ≤ p 2 ∧ p 2 ≤ 1 - p 0 ^ 2 ∧
      0 ≤ p 1 ∧ p 1 + p 2 ≤ 2}

/-- 参数曲面 $\gamma(u,v)$ 对第一个参数的偏导向量。 -/
noncomputable def partialFirst11 (γ : ℝ → ℝ → P3) (u v : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => γ s v i) u

/-- 参数曲面 $\gamma(u,v)$ 对第二个参数的偏导向量。 -/
noncomputable def partialSecond11 (γ : ℝ → ℝ → P3) (u v : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => γ u s i) v

/-- 底面 $z=0$ 参数化 $(x,y,0)$。 -/
def bottomPatch11 (x y : ℝ) : P3 :=
  ![x, y, 0]

/-- 顶面 $z=1-x^2$ 参数化 $(x,y,1-x^2)$。 -/
def topPatch11 (x y : ℝ) : P3 :=
  ![x, y, 1 - x ^ 2]

/-- 侧面 $y=0$ 参数化 $(x,0,z)$。 -/
def sideY0Patch11 (x z : ℝ) : P3 :=
  ![x, 0, z]

/-- 斜面 $y=2-z$ 参数化 $(x,2-z,z)$。 -/
def slantPatch11 (x z : ℝ) : P3 :=
  ![x, 2 - z, z]

/-- 底面 $z=0$（外法向 $\partial_y\times\partial_x=(0,0,-1)$）上的向外通量。 -/
noncomputable def bottomFlux11 : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ∫ y in (0 : ℝ)..2,
      dot3 (vecField11 (bottomPatch11 x y))
        (cross3 (partialSecond11 bottomPatch11 x y)
          (partialFirst11 bottomPatch11 x y))

/-- 顶面 $z=1-x^2$（外法向 $\partial_x\times\partial_y=(2x,0,1)$）上的向外通量。 -/
noncomputable def topFlux11 : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ∫ y in (0 : ℝ)..(2 - (1 - x ^ 2)),
      dot3 (vecField11 (topPatch11 x y))
        (cross3 (partialFirst11 topPatch11 x y)
          (partialSecond11 topPatch11 x y))

/-- 侧面 $y=0$（外法向 $\partial_x\times\partial_z=(0,-1,0)$）上的向外通量。 -/
noncomputable def sideY0Flux11 : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ∫ z in (0 : ℝ)..(1 - x ^ 2),
      dot3 (vecField11 (sideY0Patch11 x z))
        (cross3 (partialFirst11 sideY0Patch11 x z)
          (partialSecond11 sideY0Patch11 x z))

/-- 斜面 $y=2-z$（外法向 $\partial_z\times\partial_x=(0,1,1)$）上的向外通量。 -/
noncomputable def slantFlux11 : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ∫ z in (0 : ℝ)..(1 - x ^ 2),
      dot3 (vecField11 (slantPatch11 x z))
        (cross3 (partialSecond11 slantPatch11 x z)
          (partialFirst11 slantPatch11 x z))

/-- $F$ 穿过 $\partial D$ 的向外通量：四片边界曲面的向外通量之和。 -/
noncomputable def boundaryFlux11 : ℝ :=
  bottomFlux11 + topFlux11 + sideY0Flux11 + slantFlux11

end

end awesome_exams.ma127.final.y2020_spring_2.p11
