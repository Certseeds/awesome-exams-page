module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p8

@[expose] public section

/-!
# MA127 2023 春 期末 第八题的给定对象

题面：曲面 $S$ 是椭圆抛物面 $z=x^2+4y^2$ 在平面 $z=1$ 下方的部分，
按正 $k$ 分量的法向量（题面括注即“内法向量”）定向，计算
$$\iint_S \nabla\times F\cdot n\,d\sigma,$$
其中
$F=(y+x^2\ln(x^4+1))\mathbf i+(e^{\sin y}-xz)\mathbf j
 +(xz^2+\cos(z^2+1))\mathbf k$。

参数化曲面 $S$：
$\mathbf r(r,\theta)=(r\cos\theta,\ \frac r2\sin\theta,\ r^2)$，
$0\le r\le1,\ 0\le\theta\le2\pi$，覆盖整个 $S$。
面元向量取 $\partial_r\mathbf r\times\partial_\theta\mathbf r$；
其 $k$ 分量为 $r/2\ge0$（$r>0$ 时为正），与题面“正 $k$ 分量”定向一致。
旋度 `curlF8` 由场分量的偏导数定义，曲面积分 `surfaceIntegral8` 按上述
参数化直接定义为 $\int_0^{2\pi}\int_0^1
(\nabla\times F)(\mathbf r(r,\theta))\cdot
(\partial_r\mathbf r\times\partial_\theta\mathbf r)\,dr\,d\theta$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 三维叉积 $u\times v$。 -/
def cross3 (u v : P3) : P3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- 第 8 题的向量场
$F=(y+x^2\ln(x^4+1),\ e^{\sin y}-xz,\ xz^2+\cos(z^2+1))$。 -/
noncomputable def vecF8 (p : P3) : P3 :=
  ![p 1 + p 0 ^ 2 * Real.log (p 0 ^ 4 + 1),
    Real.exp (Real.sin (p 1)) - p 0 * p 2,
    p 0 * p 2 ^ 2 + Real.cos (p 2 ^ 2 + 1)]

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial8 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p i (p i + t))) 0

/-- 向量场 $F$ 的旋度 $\nabla\times F$：
$(\partial_y F_z-\partial_z F_y,\
  \partial_z F_x-\partial_x F_z,\
  \partial_x F_y-\partial_y F_x)$。 -/
noncomputable def curlF8 (p : P3) : P3 :=
  ![
    partial8 (fun q : P3 => vecF8 q 2) 1 p -
      partial8 (fun q : P3 => vecF8 q 1) 2 p,
    partial8 (fun q : P3 => vecF8 q 0) 2 p -
      partial8 (fun q : P3 => vecF8 q 2) 0 p,
    partial8 (fun q : P3 => vecF8 q 1) 0 p -
      partial8 (fun q : P3 => vecF8 q 0) 1 p]

/-- 曲面 $S$ 的参数点
$\mathbf r(r,\theta)=(r\cos\theta,\ \frac r2\sin\theta,\ r^2)$。 -/
noncomputable def surface8 (r θ : ℝ) : P3 :=
  ![r * Real.cos θ, (r / 2) * Real.sin θ, r ^ 2]

/-- 对 $r$ 的切向量 $\partial_r\mathbf r$。 -/
noncomputable def tangentR8 (r θ : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surface8 s θ i) r

/-- 对 $\theta$ 的切向量 $\partial_\theta\mathbf r$。 -/
noncomputable def tangentTheta8 (r θ : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surface8 r s i) θ

/-- 面元向量 $\partial_r\mathbf r\times\partial_\theta\mathbf r$
（其 $k$ 分量为正）。 -/
noncomputable def normal8 (r θ : ℝ) : P3 :=
  cross3 (tangentR8 r θ) (tangentTheta8 r θ)

/-- 曲面 $S$ 上按正 $k$ 分量定向的旋度通量
$\iint_S (\nabla\times F)\cdot n\,d\sigma$。 -/
noncomputable def surfaceIntegral8 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..1,
      dot3 (curlF8 (surface8 r θ)) (normal8 r θ)

end

end awesome_exams.ma127.final.y2023_spring.p8
