module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p12

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 12 题的给定对象

原题面：用散度定理求场
$\mathbf F=x^2\,\mathbf i+y^2\,\mathbf j+z^2\,\mathbf k$
穿过区域 $D$ 边界的向外通量，其中 $D$ 是实心圆柱
$x^2+y^2\le4$ 被平面 $z=0$ 与 $z=1$ 截出的区域。

形式化口径：
- $\mathbf F=(x^2,y^2,z^2)$，散度由偏导数定义；
- `divergenceIntegral12` 是散度在 $D$ 上的三重积分（柱坐标迭代积分，
  柱坐标体积元 $r\,dz\,dr\,d\theta$，区域
  $0\le\theta\le2\pi,\ 0\le r\le2,\ 0\le z\le1$）；
- `boundaryFlux12` 是 $\mathbf F$ 穿过边界三部分（侧面、上底面、下底面）
  的向外通量之和，各曲面的有向面积向量元由参数偏导叉积定义：
  - 侧面 `sideParam12(θ,z)=(2cosθ,2sinθ,z)`，
    $\partial_\theta\times\partial_z=(2\cos\theta,2\sin\theta,0)$ 向外；
  - 上底面 `topParam12(r,θ)=(r cosθ,r sinθ,1)`，
    $\partial_r\times\partial_\theta=(0,0,r)$ 向上向外；
  - 下底面 `bottomParam12(θ,r)=(r cosθ,r sinθ,0)`，
    $\partial_\theta\times\partial_r=(0,0,-r)$ 向下向外。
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

/-- 题设向量场 $\mathbf F=(x^2,\ y^2,\ z^2)$。 -/
def vectorField12 (p : P3) : P3 :=
  ![p 0 ^ 2, p 1 ^ 2, p 2 ^ 2]

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $j$ 个坐标的偏导数在点 $p$ 的值。 -/
noncomputable def partialCoord12 (f : P3 → ℝ) (j : Fin 3) (p : P3) : ℝ :=
  deriv (fun s : ℝ => f (Function.update p j s)) (p j)

/-- $\mathbf F$ 的散度 $\nabla\cdot\mathbf F$。 -/
noncomputable def divergence12 (p : P3) : ℝ :=
  partialCoord12 (fun q => vectorField12 q 0) 0 p +
    partialCoord12 (fun q => vectorField12 q 1) 1 p +
    partialCoord12 (fun q => vectorField12 q 2) 2 p

/-- 柱坐标点 $(r\cos\theta,\ r\sin\theta,\ z)$。 -/
noncomputable def cylindricalPoint12 (r θ z : ℝ) : P3 :=
  ![r * Real.cos θ, r * Real.sin θ, z]

/-- 柱坐标下散度积分的被积函数（含体积元因子 $r$）。 -/
noncomputable def divergenceIntegrand12 (r θ z : ℝ) : ℝ :=
  divergence12 (cylindricalPoint12 r θ z) * r

/-- 散度在区域 $D$ 上的三重积分（柱坐标迭代积分形式）。 -/
noncomputable def divergenceIntegral12 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..2,
      ∫ z in (0 : ℝ)..1, divergenceIntegrand12 r θ z

/-- 参数曲面 $\gamma(a,b)$ 对第一个参数的偏导向量。 -/
noncomputable def partialFirst12 (γ : ℝ → ℝ → P3) (a b : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => γ s b i) a

/-- 参数曲面 $\gamma(a,b)$ 对第二个参数的偏导向量。 -/
noncomputable def partialSecond12 (γ : ℝ → ℝ → P3) (a b : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => γ a s i) b

/-- 圆柱侧面参数化 $(2\cos\theta,2\sin\theta,z)$。 -/
noncomputable def sideParam12 (θ z : ℝ) : P3 :=
  ![2 * Real.cos θ, 2 * Real.sin θ, z]

/-- 上底面（$z=1$）参数化 $(r\cos\theta,r\sin\theta,1)$。 -/
noncomputable def topParam12 (r θ : ℝ) : P3 :=
  ![r * Real.cos θ, r * Real.sin θ, 1]

/-- 下底面（$z=0$）参数化，参数顺序为 $(\theta,r)$：
$(r\cos\theta,r\sin\theta,0)$。 -/
noncomputable def bottomParam12 (θ r : ℝ) : P3 :=
  ![r * Real.cos θ, r * Real.sin θ, 0]

/-- 圆柱侧面上的向外通量。 -/
noncomputable def sideFlux12 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (0 : ℝ)..1,
      dot3 (vectorField12 (sideParam12 θ z))
        (cross3 (partialFirst12 sideParam12 θ z)
          (partialSecond12 sideParam12 θ z))

/-- 上底面上的向外通量。 -/
noncomputable def topFlux12 : ℝ :=
  ∫ r in (0 : ℝ)..2,
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      dot3 (vectorField12 (topParam12 r θ))
        (cross3 (partialFirst12 topParam12 r θ)
          (partialSecond12 topParam12 r θ))

/-- 下底面上的向外通量。 -/
noncomputable def bottomFlux12 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..2,
      dot3 (vectorField12 (bottomParam12 θ r))
        (cross3 (partialFirst12 bottomParam12 θ r)
          (partialSecond12 bottomParam12 θ r))

/-- $\mathbf F$ 穿过 $D$ 边界的向外通量（三部分之和）。 -/
noncomputable def boundaryFlux12 : ℝ :=
  sideFlux12 + topFlux12 + bottomFlux12

end

end awesome_exams.ma127.final.y2020_spring.p12
