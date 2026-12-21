module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p4

@[expose] public section

/-!
# MA127 2023 秋 期末 第四题的给定对象

题面：求曲面 $xy+z+2^{xy}=4$ 在点 $(1,1,1)$ 处的切平面与法线方程。

用 `G4 = 0` 表示曲面，其中
$G_4(x,y,z)=xy+z+2^{xy}-4$。
`gradG4 p` 是 $G_4$ 在 $p$ 处的梯度；
`tangentPlane4` 定义为过点 `point4` 且与 `gradG4 point4` 垂直的平面，
`normalLine4` 定义为过点 `point4` 且方向为 `gradG4 point4` 的直线。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 曲面方程左端 $G_4(x,y,z)=xy+z+2^{xy}-4$。 -/
noncomputable def G4 (p : P3) : ℝ :=
  p 0 * p 1 + p 2 + (2 : ℝ) ^ (p 0 * p 1) - 4

/-- 函数对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial4 (g : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => g (Function.update p i (p i + t))) 0

/-- $G_4$ 的梯度 $\nabla G_4$。 -/
noncomputable def gradG4 (p : P3) : P3 :=
  fun i : Fin 3 => partial4 G4 i p

/-- 曲面上的点 $(1,1,1)$。 -/
def point4 : P3 :=
  ![1, 1, 1]

/-- 曲面在点 $(1,1,1)$ 处的切平面
$\{q: \nabla G_4(P)\cdot(q-P)=0\}$。 -/
noncomputable def tangentPlane4 : Set P3 :=
  {q : P3 | ∑ i : Fin 3, gradG4 point4 i * (q i - point4 i) = 0}

/-- 曲面在点 $(1,1,1)$ 处的法线
$\{P+t\nabla G_4(P):t\in\mathbb R\}$。 -/
noncomputable def normalLine4 : Set P3 :=
  {q : P3 | ∃ t : ℝ, ∀ i : Fin 3, q i = point4 i + t * gradG4 point4 i}

end

end awesome_exams.ma127.final.y2023_fall.p4
