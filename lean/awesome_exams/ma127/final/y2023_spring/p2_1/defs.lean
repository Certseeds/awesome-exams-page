module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_1

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-1 的给定对象

题面：曲面 $xyz+e^{z+x}=0$ 在点 $(1,1,-1)$ 处的切平面方程。

曲面由 $F(x,y,z)=xyz+e^{z+x}=0$ 给出；`partial21 i` 是 $F$ 对第 $i$ 个坐标的偏导数
（用一元切片的导数定义），`gradF21` 为梯度。
点 `point21` 处的切平面定义为过该点且垂直于梯度的平面
$\{q\mid \nabla F(P)\cdot(q-P)=0\}$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 题设曲面方程左端 $F(x,y,z)=xyz+e^{z+x}$。 -/
noncomputable def F21 (p : P3) : ℝ :=
  p 0 * p 1 * p 2 + Real.exp (p 2 + p 0)

/-- 曲面上的点 $P=(1,1,-1)$。 -/
def point21 : P3 :=
  ![1, 1, -1]

/-- $F$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial21 (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => F21 (Function.update p i (p i + t))) 0

/-- $F$ 在点 $p$ 处的梯度。 -/
noncomputable def gradF21 (p : P3) : P3 :=
  fun i : Fin 3 => partial21 i p

/-- 曲面在点 $p$ 处的切平面（过 $p$ 且与梯度垂直的平面）。 -/
noncomputable def tangentPlane21 (p : P3) : Set P3 :=
  {q : P3 | ∑ i : Fin 3, gradF21 p i * (q i - p i) = 0}

end

end awesome_exams.ma127.final.y2023_spring.p2_1
