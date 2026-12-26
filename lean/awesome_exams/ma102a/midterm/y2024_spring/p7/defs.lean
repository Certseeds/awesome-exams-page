module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p7

@[expose] public section

/-!
# MA102a 2024 春 期中 第七题的给定对象

设映射 $f(x, y, z)=\binom{x+y+z}{xyz}$ 与
$g(u, v)=(a\sin u\cos v,\ a\sin u\sin v,\ a\cos u)^{T}$（含参数 $a\in\mathbb{R}$），
求复合映射 $f\circ g$ 的 Jacobi 矩阵。
-/

/-- 映射 $f(x,y,z)=(x+y+z,\ xyz)$。 -/
noncomputable def f0 (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2.1 + p.2.2, p.1 * p.2.1 * p.2.2)

/-- 映射 $g(u,v)=(a\sin u\cos v,\ a\sin u\sin v,\ a\cos u)$，其中 $a$ 为常数参数。 -/
noncomputable def g0 (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a * Real.sin p.1 * Real.cos p.2,
   a * Real.sin p.1 * Real.sin p.2,
   a * Real.cos p.1)

/-- 复合映射 $h=f\circ g$。 -/
noncomputable def h (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  f0 (g0 a p)

/-- $f$ 在 $(x,y,z)$ 处的 Jacobi 矩阵：第一行为 $(1,1,1)$，第二行为 $(yz,xz,xy)$。 -/
noncomputable def Jf (p : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 1, 1; p.2.1 * p.2.2, p.1 * p.2.2, p.1 * p.2.1]

/-- $g$ 在 $(u,v)$ 处（参数为 $a$）的 Jacobi 矩阵。 -/
noncomputable def Jg (a u v : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![a * Real.cos u * Real.cos v, -a * Real.sin u * Real.sin v;
     a * Real.cos u * Real.sin v, a * Real.sin u * Real.cos v;
     -a * Real.sin u, 0]

/-- 链式法则相乘并化简后的 $2\times2$ Jacobi 矩阵（保留参数 $a$，与参考答案一致）。 -/
noncomputable def jacobiH (a u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * Real.cos u * (Real.sin v + Real.cos v) - a * Real.sin u,
     a * Real.sin u * (Real.cos v - Real.sin v);
     a ^ 3 * Real.sin u * Real.sin v * Real.cos v * (2 * Real.cos u ^ 2 - Real.sin u ^ 2),
     a ^ 3 * Real.sin u ^ 2 * Real.cos u * (Real.cos v ^ 2 - Real.sin v ^ 2)]

end

end awesome_exams.ma102a.midterm.y2024_spring.p7
