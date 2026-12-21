module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_3

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-3 的给定对象

题面：曲面 $z=x\cos y-y e^x$ 在点 $(0,0,0)$ 处的切平面方程。

曲面由 $F(x,y,z)=x\cos y-y e^x-z=0$ 给出；`partial23 i` 是 $F$
对第 $i$ 个坐标的偏导数，`gradF23` 为梯度。切平面定义为过该点
且垂直于梯度的平面 $\{q\mid \nabla F(P)\cdot(q-P)=0\}$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 曲面方程左端 $F(x,y,z)=x\cos y-y e^x-z$。 -/
noncomputable def F23 (p : P3) : ℝ :=
  p 0 * Real.cos (p 1) - p 1 * Real.exp (p 0) - p 2

/-- 曲面上的点 $P=(0,0,0)$。 -/
def point23 : P3 :=
  ![0, 0, 0]

/-- $F$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial23 (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => F23 (Function.update p i (p i + t))) 0

/-- $F$ 在点 $p$ 处的梯度。 -/
noncomputable def gradF23 (p : P3) : P3 :=
  fun i : Fin 3 => partial23 i p

/-- 曲面在点 $p$ 处的切平面（过 $p$ 且与梯度垂直的平面）。 -/
noncomputable def tangentPlane23 (p : P3) : Set P3 :=
  {q : P3 | ∑ i : Fin 3, gradF23 p i * (q i - p i) = 0}

end

end awesome_exams.ma127.final.y2024_spring.p2_3
