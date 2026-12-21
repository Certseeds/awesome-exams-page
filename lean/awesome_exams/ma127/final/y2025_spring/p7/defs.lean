module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 第七题的给定对象

题面：向量场
$$F=\left(3xy^2+e^{y^2}\cos(y^2+z^2)\right)\mathbf i
  +(6x^2y-yz^2)\mathbf j
  +\left(\frac{z^3}{3}+\ln(x^2+y^2)\right)\mathbf k$$
穿过区域
$\Omega=\{(x,y,z)\mid 0\le z\le1-(2x^2+y^2)\}$ 边界的向外通量。

这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$。
区域 $\Omega$ 在 $xy$ 平面上的投影为椭圆盘
`ellipse7`（$2x^2+y^2\le1$），其边界 $\partial\Omega$ 由两片光滑图曲面组成：
顶面 `surfTop7`（$z=1-2x^2-y^2$）与底面 `surfBot7`（$z=0$）。
两片曲面分别用 `deriv` 与 `cross3` 定义外向法向量元（顶面为
$\partial_x\times\partial_y=(4x,2y,1)$，指向外侧 $+z$；底面为
$\partial_y\times\partial_x=(0,0,-1)$，指向外侧 $-z$），
真实边界外向通量由两片曲面通量之和 `boundaryFlux7` 给出。
同时 `divF7` 由 `vecF7` 各分量的一元切片偏导数之和定义，用于在区域 `region7`
上计算散度体积分 $\iiint_\Omega\operatorname{div}F\,dV$。

建模说明：第三分量中的 $\ln(x^2+y^2)$ 在 $z$ 轴（$x=y=0$）处有对数奇点，
但它在投影椭圆盘上 $L^1$ 可积，故上下两片边界曲面积分均绝对收敛，且相加时
$\pm\ln(x^2+y^2)$ 严格抵消；其值与散度体积分 $\iiint_\Omega\operatorname{div}F\,dV$
一致。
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

/-- 区域 $\Omega$ 在 $xy$ 平面上的投影：椭圆盘 $2x^2+y^2\le 1$。 -/
def ellipse7 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 2 * p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- 闭区域 $\Omega=\{(x,y,z)\mid 0\le z\le1-2x^2-y^2\}$。 -/
def region7 : Set P3 :=
  {p : P3 | 0 ≤ p 2 ∧ p 2 ≤ 1 - 2 * p 0 ^ 2 - p 1 ^ 2}

/-- 第 7 题的向量场
$F=(3xy^2+e^{y^2}\cos(y^2+z^2),\ 6x^2y-yz^2,\ z^3/3+\ln(x^2+y^2))$。 -/
noncomputable def vecF7 (p : P3) : P3 :=
  ![3 * p 0 * p 1 ^ 2 +
      Real.exp (p 1 ^ 2) * Real.cos (p 1 ^ 2 + p 2 ^ 2),
    6 * p 0 ^ 2 * p 1 - p 1 * p 2 ^ 2,
    p 2 ^ 3 / 3 + Real.log (p 0 ^ 2 + p 1 ^ 2)]

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial7 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p i (p i + t))) 0

/-- 向量场 $F$ 的散度 $\nabla\cdot F$。 -/
noncomputable def divF7 (p : P3) : ℝ :=
  ∑ i : Fin 3, partial7 (fun q : P3 => vecF7 q i) i p

/-- 顶面 $z=1-2x^2-y^2$ 的参数化 $(x, y, 1-2x^2-y^2)$。 -/
def surfTop7 (x y : ℝ) : P3 :=
  ![x, y, 1 - 2 * x ^ 2 - y ^ 2]

/-- 底面 $z=0$ 的参数化 $(x, y, 0)$。 -/
def surfBot7 (x y : ℝ) : P3 :=
  ![x, y, 0]

/-- 顶面对 $x$ 的切向量 $\partial_x\mathbf r_{\mathrm{top}}$。 -/
noncomputable def tangentXTop7 (x y : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfTop7 s y i) x

/-- 顶面对 $y$ 的切向量 $\partial_y\mathbf r_{\mathrm{top}}$。 -/
noncomputable def tangentYTop7 (x y : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfTop7 x s i) y

/-- 顶面的外向（正 $k$ 分量）法向量元 $\partial_x\times\partial_y$。 -/
noncomputable def normalTop7 (x y : ℝ) : P3 :=
  cross3 (tangentXTop7 x y) (tangentYTop7 x y)

/-- 底面对 $x$ 的切向量 $\partial_x\mathbf r_{\mathrm{bot}}$。 -/
noncomputable def tangentXBot7 (x y : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfBot7 s y i) x

/-- 底面对 $y$ 的切向量 $\partial_y\mathbf r_{\mathrm{bot}}$。 -/
noncomputable def tangentYBot7 (x y : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfBot7 x s i) y

/-- 底面的外向（负 $k$ 分量）法向量元 $\partial_y\times\partial_x$。 -/
noncomputable def normalBot7 (x y : ℝ) : P3 :=
  cross3 (tangentYBot7 x y) (tangentXBot7 x y)

/-- $F$ 通过闭区域 $\Omega$ 边界（顶面与底面）从内向外的真实边界通量。 -/
noncomputable def boundaryFlux7 : ℝ :=
  (∫ p in ellipse7, dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2)) +
    (∫ p in ellipse7, dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2))

end

end awesome_exams.ma127.final.y2025_spring.p7
