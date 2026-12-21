module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p8

open MeasureTheory

@[expose] public section

/-!
# MA127 2024 春 期末 第八题的给定对象

题面：向量场
$$F=\left(x+e^{yz}\right)i+\left(2y-\ln(1+x^2)\right)j
  -\left(z+\frac{1-x}{1+y^2}\right)k$$
定义在由曲面 $y=x^2+4z^2$ 与 $y=36-3x^2-5z^2$ 所围成的闭区域
$D$ 上，求 $F$ 穿过 $D$ 边界的外侧通量。

这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$。
`region8` 用上下曲面不等式直接表示闭区域 $D$；
`ellipse8` 表示两曲面在 $xz$ 平面上的投影椭圆盘；
`surfS1_8`、`surfS2_8` 与 `normalS1_8`、`normalS2_8` 分别给出下、上边界曲面的参数化及
由偏导与叉积构造的外向法向量元；
`boundaryFlux8` 按第二型曲面积分定义穿过 $\partial D = S_1 \cup S_2$ 的真实外向通量；
`divF8` 由场各分量的一元切片偏导数之和定义。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 三维向量叉积 $u \times v$。 -/
def cross3 (u v : P3) : P3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- 闭区域 $D$：夹在曲面 $y=x^2+4z^2$ 与 $y=36-3x^2-5z^2$ 之间。 -/
def region8 : Set P3 :=
  {p : P3 |
    p 0 ^ 2 + 4 * p 2 ^ 2 ≤ p 1 ∧
      p 1 ≤ 36 - 3 * p 0 ^ 2 - 5 * p 2 ^ 2}

/-- 两曲面交线在 $xz$ 平面上的投影椭圆盘 $4x^2+9z^2\le 36$。 -/
def ellipse8 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 4 * p.1 ^ 2 + 9 * p.2 ^ 2 ≤ 36}

/-- 下边界参数曲面 $S_1: y = x^2 + 4z^2$。 -/
def surfS1_8 (x z : ℝ) : P3 :=
  ![x, x ^ 2 + 4 * z ^ 2, z]

/-- 上边界参数曲面 $S_2: y = 36 - 3x^2 - 5z^2$。 -/
def surfS2_8 (x z : ℝ) : P3 :=
  ![x, 36 - 3 * x ^ 2 - 5 * z ^ 2, z]

/-- 曲面 $S_1$ 的外向法向量元 $\partial_x r_1 \times \partial_z r_1$（指向 $-y$ 方向）。 -/
noncomputable def normalS1_8 (x z : ℝ) : P3 :=
  cross3
    (fun i : Fin 3 => deriv (fun t : ℝ => surfS1_8 t z i) x)
    (fun i : Fin 3 => deriv (fun t : ℝ => surfS1_8 x t i) z)

/-- 曲面 $S_2$ 的外向法向量元 $\partial_z r_2 \times \partial_x r_2$（指向 $+y$ 方向）。 -/
noncomputable def normalS2_8 (x z : ℝ) : P3 :=
  cross3
    (fun i : Fin 3 => deriv (fun t : ℝ => surfS2_8 x t i) z)
    (fun i : Fin 3 => deriv (fun t : ℝ => surfS2_8 t z i) x)

/-- 第 8 题的向量场
$F=(x+e^{yz},\ 2y-\ln(1+x^2),\ -(z+\frac{1-x}{1+y^2}))$。 -/
noncomputable def vecF8 (p : P3) : P3 :=
  ![p 0 + Real.exp (p 1 * p 2),
    2 * p 1 - Real.log (1 + p 0 ^ 2),
    -(p 2 + (1 - p 0) / (1 + p 1 ^ 2))]

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial8 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p i (p i + t))) 0

/-- 向量场 $F$ 的散度 $\nabla\cdot F$。 -/
noncomputable def divF8 (p : P3) : ℝ :=
  ∑ i : Fin 3, partial8 (fun q : P3 => vecF8 q i) i p

/-- $F$ 穿过闭区域 $D$ 边界 $\partial D = S_1 \cup S_2$ 的真实外向曲面积分通量。 -/
noncomputable def boundaryFlux8 : ℝ :=
  (∫ p in ellipse8, dot3 (vecF8 (surfS1_8 p.1 p.2)) (normalS1_8 p.1 p.2)) +
    (∫ p in ellipse8, dot3 (vecF8 (surfS2_8 p.1 p.2)) (normalS2_8 p.1 p.2))

end

end awesome_exams.ma127.final.y2024_spring.p8
