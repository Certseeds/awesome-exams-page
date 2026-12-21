module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 春 期末 第七题的给定对象

题面：向量场
$$F(x,y,z)=(z+xy^{2})\mathbf i+(2y+y^{3})\mathbf j-4zy^{2}\mathbf k$$
定义在夹在曲面
$S_1: z=(x^2+y^2)^2-1$ 与 $S_2: z=4-4(x^2+y^2)$ 之间的闭区域 $V$ 上，
使用散度定理计算 $F$ 通过 $V$ 的边界从内向外的通量。

按题面，闭区域 $V$ 投影在单位圆盘 `disk7` 上，上表面为
`surfTop7`（$z=4-4(x^2+y^2)$）、下表面为 `surfBot7`（$z=(x^2+y^2)^2-1$）。
两片曲面分别用 `deriv` 与 `cross3` 定义外向法向量元（上侧 $\partial_u\times\partial_v$，
$k$ 分量为 $+1$；下侧 $\partial_v\times\partial_u$，$k$ 分量为 $-1$），
真实边界外向通量由两片曲面通量之和 `boundaryFlux7` 给出。
同时 `divF7` 由 `vecF7` 各分量的一元切片偏导数之和定义，用于在区域 `region7`
上直接计算散度体积分 $\iiint_V \operatorname{div}F\,dV$。
两曲面交于 $(x^2+y^2)=1,\ z=0$，不等式本身已强制 $x^2+y^2\le1$。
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

/-- 区域 $V$ 在 $xy$ 平面上的投影：单位圆盘 $x^2+y^2\le 1$。 -/
def disk7 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- 闭区域 $V$：夹在
$z=(x^2+y^2)^2-1$ 与 $z=4-4(x^2+y^2)$ 之间。 -/
def region7 : Set P3 :=
  {p : P3 |
    (p 0 ^ 2 + p 1 ^ 2) ^ 2 - 1 ≤ p 2 ∧
      p 2 ≤ 4 - 4 * (p 0 ^ 2 + p 1 ^ 2)}

/-- 第 7 题的向量场
$F(x,y,z)=(z+xy^2,\ 2y+y^3,\ -4zy^2)$。 -/
noncomputable def vecF7 (p : P3) : P3 :=
  ![p 2 + p 0 * p 1 ^ 2,
    2 * p 1 + p 1 ^ 3,
    -4 * p 2 * p 1 ^ 2]

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial7 (f : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p i (p i + t))) 0

/-- 向量场 $F$ 的散度 $\nabla\cdot F$。 -/
noncomputable def divF7 (p : P3) : ℝ :=
  ∑ i : Fin 3, partial7 (fun q : P3 => vecF7 q i) i p

/-- 上表面 $S_2$ 的参数化 $(u, v, 4 - 4(u^2+v^2))$。 -/
def surfTop7 (u v : ℝ) : P3 :=
  ![u, v, 4 - 4 * (u ^ 2 + v ^ 2)]

/-- 下表面 $S_1$ 的参数化 $(u, v, (u^2+v^2)^2 - 1)$。 -/
def surfBot7 (u v : ℝ) : P3 :=
  ![u, v, (u ^ 2 + v ^ 2) ^ 2 - 1]

/-- 上表面对 $u$ 的切向量 $\partial_u\mathbf r_{\mathrm{top}}$。 -/
noncomputable def tangentUTop7 (u v : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfTop7 s v i) u

/-- 上表面对 $v$ 的切向量 $\partial_v\mathbf r_{\mathrm{top}}$。 -/
noncomputable def tangentVTop7 (u v : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfTop7 u s i) v

/-- 上表面的外向（正 $k$ 分量）法向量元 $\partial_u\times\partial_v$。 -/
noncomputable def normalTop7 (u v : ℝ) : P3 :=
  cross3 (tangentUTop7 u v) (tangentVTop7 u v)

/-- 下表面对 $u$ 的切向量 $\partial_u\mathbf r_{\mathrm{bot}}$。 -/
noncomputable def tangentUBot7 (u v : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfBot7 s v i) u

/-- 下表面对 $v$ 的切向量 $\partial_v\mathbf r_{\mathrm{bot}}$。 -/
noncomputable def tangentVBot7 (u v : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => surfBot7 u s i) v

/-- 下表面的外向（负 $k$ 分量）法向量元 $\partial_v\times\partial_u$。 -/
noncomputable def normalBot7 (u v : ℝ) : P3 :=
  cross3 (tangentVBot7 u v) (tangentUBot7 u v)

/-- $F$ 通过闭区域 $V$ 边界（上表面 $S_2$ 与下表面 $S_1$）从内向外的真实边界通量。 -/
noncomputable def boundaryFlux7 : ℝ :=
  (∫ p in disk7, dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2)) +
    (∫ p in disk7, dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2))

end

end awesome_exams.ma127.final.y2023_spring.p7
