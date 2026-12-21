module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_2

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-2 的给定对象

题面：函数 $f(x,y,z)=x^2y+z^2$ 在点 $(1,2,0)$ 处沿向量
$v=\langle1,2,2\rangle$ 的方向的方向导数。

方向导数按标准口径沿单位向量计算：先给出原向量 `vec12` 与三维欧氏范数
`norm3`，再将单位方向定义为 `unitDir12 := v / norm3 v`。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 题设函数 $f(x,y,z)=x^2 y + z^2$。 -/
def f12 (p : P3) : ℝ :=
  p 0 ^ 2 * p 1 + p 2 ^ 2

/-- 点 $(1,2,0)$。 -/
def point12 : P3 :=
  ![1, 2, 0]

/-- 题设方向向量 $v=\langle1,2,2\rangle$。 -/
def vec12 : P3 :=
  ![1, 2, 2]

/-- 三维向量的欧氏范数 $\|v\|=\sqrt{v_0^2+v_1^2+v_2^2}$。 -/
noncomputable def norm3 (v : P3) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

/-- 向量 $v=\langle1,2,2\rangle$ 对应的单位方向向量 $v/\|v\|$。 -/
noncomputable def unitDir12 : P3 :=
  fun i => vec12 i / norm3 vec12

/-- 在点 `point12` 沿方向 `u` 的方向导数
$\left.\frac{d}{dt}\right|_{t=0} f(P+t u)$。 -/
noncomputable def dirDeriv12 (u : P3) : ℝ :=
  deriv (fun t : ℝ => f12 (fun i : Fin 3 => point12 i + t * u i)) 0

end

end awesome_exams.ma127.final.y2023_spring.p1_2
