module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_1

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-1 的给定对象

题面给出曲线
$$\mathbf r(t)=\left(1+\frac{1}{t^2}\right)\mathbf i
  +\left(1-\frac{3}{t}\right)\mathbf j+t^2\mathbf k$$
及其上一点 $P=(2,-2,1)$。这里 `curve11 1 = point11`，故 $P$ 对应参数 $t=1$；
`tangent11` 为曲线在 $t=1$ 处的切向量（逐坐标求导）。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 曲线 $\mathbf r(t)=\left(1+\frac{1}{t^2},\ 1-\frac{3}{t},\ t^2\right)$。 -/
noncomputable def curve11 (t : ℝ) : P3 :=
  ![1 + 1 / t ^ 2, 1 - 3 / t, t ^ 2]

/-- 曲线上的点 $P=(2,-2,1)$。 -/
def point11 : P3 :=
  ![2, -2, 1]

/-- 曲线在 $t=1$ 处的切向量 $\mathbf r'(1)$。 -/
noncomputable def tangent11 : P3 :=
  fun i : Fin 3 => deriv (fun t : ℝ => curve11 t i) 1

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 选项 (A) 的向量 $\langle 1,2,1\rangle$。 -/
def optionA11 : P3 :=
  ![1, 2, 1]

/-- 选项 (B) 的向量 $\langle 1,2,2\rangle$。 -/
def optionB11 : P3 :=
  ![1, 2, 2]

/-- 选项 (C) 的向量 $\langle -1,-2,2\rangle$。 -/
def optionC11 : P3 :=
  ![-1, -2, 2]

/-- 选项 (D) 的向量 $\langle -1,-2,-2\rangle$。 -/
def optionD11 : P3 :=
  ![-1, -2, -2]

end

end awesome_exams.ma127.final.y2023_spring.p1_1
