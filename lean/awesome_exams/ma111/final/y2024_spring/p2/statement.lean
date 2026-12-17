module

public import awesome_exams.ma111.final.y2024_spring.p2.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p2

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 2 题命题

本文件形式化第 2 题两小问：
- `p2_1_stmt`：在开矩形 $X = (-0.01, 2\pi) \times (-0.01, 2\pi)$ 上，
  $f(x,y) = \cos x \cos y$ 的全部局部极大点、局部极大值、局部极小点与局部极小值；
- `p2_2_stmt`：在所有实 $2 \times 2$ 正交矩阵上，$f(A) = \operatorname{tr}(A^2)$ 的
  全局最大值与最大值点、全局最小值与最小值点。
-/

/-- 第 2-1 题：在开矩形 $X = (-0.01, 2\pi) \times (-0.01, 2\pi)$ 上，
$f(x,y) = (\cos x)(\cos y)$ 的局部极大点恰为 $(0, 0)$ 与 $(\pi, \pi)$，且在这些点处
$f = 1$；局部极小点恰为 $(0, \pi)$ 与 $(\pi, 0)$，且在这些点处 $f = -1$。 -/
abbrev p2_1_stmt : Prop :=
  (∀ p : X21, IsLocalMax f21 p ↔ p.1 = (0, 0) ∨ p.1 = (Real.pi, Real.pi)) ∧
  (∀ p : X21, IsLocalMin f21 p ↔ p.1 = (0, Real.pi) ∨ p.1 = (Real.pi, 0)) ∧
  (∀ p : X21, p.1 = (0, 0) ∨ p.1 = (Real.pi, Real.pi) → f21 p = 1) ∧
  (∀ p : X21, p.1 = (0, Real.pi) ∨ p.1 = (Real.pi, 0) → f21 p = -1)

/-- 第 2-2 题：在所有实 $2 \times 2$ 正交矩阵组成的集合 `O2` 上，
$f(A) = \operatorname{tr}(A^2)$ 的全局最大值为 $2$，且最大值点恰为
$I$、$-I$ 以及所有行列式等于 $-1$ 的正交矩阵；全局最小值为 $-2$，
且最小值点恰为 $J_2$ 与 $-J_2$。 -/
abbrev p2_2_stmt : Prop :=
  (∃ A : O2, f22 A = 2) ∧
  (∀ A : O2, f22 A ≤ 2) ∧
  (∃ A : O2, f22 A = -2) ∧
  (∀ A : O2, -2 ≤ f22 A) ∧
  (∀ A : O2, f22 A = 2 ↔ A.1 = 1 ∨ A.1 = -1 ∨ A.1.det = -1) ∧
  (∀ A : O2, f22 A = -2 ↔ A.1 = J2 ∨ A.1 = -J2)

/-- 第 2 题总命题：`2-1` 与 `2-2` 两小问的合取。 -/
abbrev p2_stmt : Prop :=
  p2_1_stmt ∧ p2_2_stmt

end

end awesome_exams.ma111.final.y2024_spring.p2
