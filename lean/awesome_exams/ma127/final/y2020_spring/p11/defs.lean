module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p11

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 11 题的给定对象

原题面：用斯托克斯定理计算场
$\mathbf F=y\,\mathbf i+xz\,\mathbf j+x^2\,\mathbf k$
沿曲线 $C$ 的环流量，其中 $C$ 是平面 $x+y+z=1$ 在第一卦限截出的
三角形的边界，从上方看为逆时针方向。

几何对象：
- 三角形顶点 $A=(1,0,0)$、$B=(0,1,0)$、$C=(0,0,1)$；
- 从上方（$z$ 轴正向）看逆时针方向对应边界定向
  $A\to B\to C\to A$，其诱导曲面法向量朝上；
- 曲面为参数化 $\mathbf r(x,y)=(x,y,1-x-y)$，
  $(x,y)$ 取三角形 $0\le x\le1,\ 0\le y\le1-x$。

形式化口径：
- 旋度 `curl11` 由向量场各分量对坐标的偏导数按标准公式定义；
- 环流量 `circulation11` 为三段边界线积分之和；
- 曲面通量 `surfaceFlux11` 为旋度在朝上参数曲面上的通量积分；
- 斯托克斯定理断言 `circulation11 = surfaceFlux11`。
-/

/-- $\mathbb R^3$ 中的点/向量（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross3 (u v : P3) : P3 :=
  ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

/-- 题设向量场 $\mathbf F=(y,\ xz,\ x^2)$。 -/
def vectorField11 (p : P3) : P3 :=
  ![p 1, p 0 * p 2, (p 0) ^ 2]

/-- 向量场 $F$ 的分量对第 $j$ 个坐标的偏导数所成的向量。 -/
noncomputable def partialCoordVec11 (F : P3 → P3) (j : Fin 3) (p : P3) : P3 :=
  fun i => deriv (fun s : ℝ => F (Function.update p j s) i) (p j)

/-- 向量场的旋度 $\nabla\times\mathbf F$。 -/
noncomputable def curl11 (p : P3) : P3 :=
  ![
    partialCoordVec11 vectorField11 1 p 2 - partialCoordVec11 vectorField11 2 p 1,
    partialCoordVec11 vectorField11 2 p 0 - partialCoordVec11 vectorField11 0 p 2,
    partialCoordVec11 vectorField11 0 p 1 - partialCoordVec11 vectorField11 1 p 0
  ]

/-- 边界线段 $A\to B$：$(1-t,\ t,\ 0)$。 -/
noncomputable def segAB11 (t : ℝ) : P3 :=
  ![1 - t, t, 0]

/-- 边界线段 $B\to C$：$(0,\ 1-t,\ t)$。 -/
noncomputable def segBC11 (t : ℝ) : P3 :=
  ![0, 1 - t, t]

/-- 边界线段 $C\to A$：$(t,\ 0,\ 1-t)$。 -/
noncomputable def segCA11 (t : ℝ) : P3 :=
  ![t, 0, 1 - t]

/-- 参数曲线的速度向量（逐坐标求导）。 -/
noncomputable def curveVel11 (γ : ℝ → P3) (t : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => γ s i) t

/-- 沿一条参数曲线的线积分
$\int_0^1\mathbf F(\gamma(t))\cdot\gamma'(t)\,dt$。 -/
noncomputable def lineIntegral11 (γ : ℝ → P3) : ℝ :=
  ∫ t in (0 : ℝ)..1, dot3 (vectorField11 (γ t)) (curveVel11 γ t)

/-- 沿三角形边界 $A\to B\to C\to A$ 的环流量。 -/
noncomputable def circulation11 : ℝ :=
  lineIntegral11 segAB11 + lineIntegral11 segBC11 + lineIntegral11 segCA11

/-- 平面三角形参数化 $\mathbf r(x,y)=(x,y,1-x-y)$。 -/
noncomputable def planeParam11 (x y : ℝ) : P3 :=
  ![x, y, 1 - x - y]

/-- 参数化对 $x$ 的偏导向量。 -/
noncomputable def planeDx11 (x y : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => planeParam11 s y i) x

/-- 参数化对 $y$ 的偏导向量。 -/
noncomputable def planeDy11 (x y : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => planeParam11 x s i) y

/-- 参数曲面的有向面积向量元 $\partial_x\mathbf r\times\partial_y\mathbf r$。 -/
noncomputable def orientedArea11 (x y : ℝ) : P3 :=
  cross3 (planeDx11 x y) (planeDy11 x y)

/-- 旋度在朝上三角形曲面上的通量积分。 -/
noncomputable def surfaceFlux11 : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      dot3 (curl11 (planeParam11 x y)) (orientedArea11 x y)

end

end awesome_exams.ma127.final.y2020_spring.p11
