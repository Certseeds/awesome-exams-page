module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p3

@[expose] public section

/-!
# MA127 2023 秋 期末 第三题的给定对象

题面：设 $n$ 是曲面 $3x^2+y^2+z^2=3$ 指向内部的单位法向量，
求函数
$$f(x,y,z)=\frac{\sqrt{x^2+y^2+z^2}}{(y+z+1)^2}$$
在点 $(1,0,0)$ 沿方向 $n$ 的方向导数。

这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$。
曲面由隐式方程 `surfaceF3 = 0` 给出；`grad3` 是 `surfaceF3` 的梯度，
`inwardNormal3` 取负梯度方向并单位化（负梯度指向曲面内部），
`dirDeriv3 u` 按定义 $\left.\frac{d}{dt}\right|_{t=0} f(P+t u)$ 计算。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量的欧氏范数。 -/
noncomputable def norm3 (u : P3) : ℝ :=
  Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

/-- 曲面方程左端 $F(x,y,z)=3x^2+y^2+z^2-3$。 -/
noncomputable def surfaceF3 (p : P3) : ℝ :=
  3 * p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 3

/-- 函数对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial3 (g : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => g (Function.update p i (p i + t))) 0

/-- $F(x,y,z)=3x^2+y^2+z^2-3$ 的梯度。 -/
noncomputable def grad3 (p : P3) : P3 :=
  fun i : Fin 3 => partial3 surfaceF3 i p

/-- 曲面上的点 $P=(1,0,0)$。 -/
def point3 : P3 :=
  ![1, 0, 0]

/-- 曲面在 $P$ 处指向内部的单位法向量 $n=-\nabla F(P)/\|\nabla F(P)\|$。 -/
noncomputable def inwardNormal3 : P3 :=
  fun i : Fin 3 => -grad3 point3 i / norm3 (grad3 point3)

/-- 题设函数
$f(x,y,z)=\dfrac{\sqrt{x^2+y^2+z^2}}{(y+z+1)^2}$。 -/
noncomputable def f3 (p : P3) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / (p 1 + p 2 + 1) ^ 2

/-- 在点 $P$ 沿方向 $u$ 的方向导数
$\left.\frac{d}{dt}\right|_{t=0}f(P+t u)$。 -/
noncomputable def dirDeriv3 (u : P3) : ℝ :=
  deriv (fun t : ℝ => f3 (fun i : Fin 3 => point3 i + t * u i)) 0

end

end awesome_exams.ma127.final.y2023_fall.p3
