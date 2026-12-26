module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p8

@[expose] public section

/-!
# MA102a 2021 春 期中 第 8 题的给定对象

题面核对说明：原题面写作
$S=\{(x_{1},x_{2},\cdots,x_{n}); x_{1}^{2}+x_{2}^{2}+\cdots+x_{n}^{2}=a_{n}^{2}\}$
而条件括号内写 $(0<a<+\infty)$。其中 $a_{n}$ 的下标 $n$ 是题面笔误，与括号中的 $a$
指同一个球面半径参数（$a>0$），$n$ 是欧氏空间的维数。
因此球面记为 $S_n(a)=\{x\in\mathbb{R}^n\mid x_1^2+\dots+x_n^2=a^2\}$（即 $\|x\|_2=a$），
在 Lean 中用 `Fin n → ℝ` 上的坐标平方和编码。
-/

/-- $n$ 维欧氏空间中以原点为中心、半径为 $a$ 的球面
$S_n(a)=\{x\in\mathbb{R}^n\mid \sum_{i=1}^n x_i^2=a^2\}$。 -/
noncomputable def sphereN (n : ℕ) (a : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∑ i : Fin n, x i ^ 2 = a ^ 2}

end

end awesome_exams.ma102a.midterm.y2021_spring.p8
