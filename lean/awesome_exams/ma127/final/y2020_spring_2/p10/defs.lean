module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p10

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）10 的给定对象

向量场 $F=xz\,i+yz\,j+xy\,k$，曲面 $S$ 为球面 $x^2+y^2+z^2=4$
位于柱面 $x^2+y^2=1$ 内部且在 $xy$ 平面上方的部分（球冠）。

用法向朝上（即球面外侧）的参数化
$$r(r,\theta)=(r\cos\theta,\ r\sin\theta,\ \sqrt{4-r^2}),
\qquad 0\le r\le1,\ 0\le\theta\le2\pi,$$
有向面积向量元为
$$r_r\times r_\theta,$$
其 $z$ 分量为 $r>0$，故方向朝上，与题面边界从上方看逆时针的定向一致。

旋度 $\nabla\times F$ 按标准定义用偏导数计算；曲面积分
$\iint_S(\nabla\times F)\cdot n\,d\sigma$ 按上述参数化定义为二重积分。
-/

/-- $\mathbb R^3$ 中的向量。 -/
abbrev P3 := Fin 3 → ℝ

/-- 向量场 $F=(xz,yz,xy)$。 -/
def vecField10 (p : P3) : P3 :=
  ![p 0 * p 2, p 1 * p 2, p 0 * p 1]

/-- 函数 $f$ 沿第 $i$ 个坐标方向在点 $p$ 处的偏导数。 -/
noncomputable def partial10 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun s : ℝ => f (Function.update p i s)) (p i)

/-- 向量场 $F$ 的旋度 $\nabla\times F$。 -/
noncomputable def curl10 (p : P3) : P3 :=
  ![partial10 (fun q => vecField10 q 2) 1 p -
      partial10 (fun q => vecField10 q 1) 2 p,
    partial10 (fun q => vecField10 q 0) 2 p -
      partial10 (fun q => vecField10 q 2) 0 p,
    partial10 (fun q => vecField10 q 1) 0 p -
      partial10 (fun q => vecField10 q 0) 1 p]

/-- 球冠的参数化 $r(r,\theta)=(r\cos\theta,r\sin\theta,\sqrt{4-r^2})$。 -/
noncomputable def cap10 (r θ : ℝ) : P3 :=
  ![r * Real.cos θ, r * Real.sin θ, Real.sqrt (4 - r ^ 2)]

/-- 参数化对 $r$ 的偏导 $\partial_r(\text{cap})$。 -/
noncomputable def partialR10 (r θ : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => cap10 s θ i) r

/-- 参数化对 $\theta$ 的偏导 $\partial_\theta(\text{cap})$。 -/
noncomputable def partialTheta10 (r θ : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => cap10 r s i) θ

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot10 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross10 (u v : P3) : P3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- 朝上的有向面积向量元 $r_r\times r_\theta$。 -/
noncomputable def areaVec10 (r θ : ℝ) : P3 :=
  cross10 (partialR10 r θ) (partialTheta10 r θ)

/-- 曲面积分 $\iint_S(\nabla\times F)\cdot n\,d\sigma$（按上述参数化）。 -/
noncomputable def surfaceIntegral10 : ℝ :=
  ∫ r in (0 : ℝ)..1,
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      dot10 (curl10 (cap10 r θ)) (areaVec10 r θ)

end

end awesome_exams.ma127.final.y2020_spring_2.p10
