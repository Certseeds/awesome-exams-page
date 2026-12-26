module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p6

@[expose] public section

/-!
# MA127 2019 春 期中 第六题（平面方程）的给定对象

题面：求过点 $P=(2,-1,-1)$、$Q=(1,0,-1)$ 且垂直于平面
$2x+3y-5z+6=0$ 的平面方程。

$P$、$Q$ 及法向量用 `Fin 3 → ℝ` 表示：
- 给定平面 $2x+3y-5z+6=0$ 的法向量为 $n_0=(2,3,-5)$；
- 所求平面过 $P$，其法向量可取
  $n=(1,1,1)=\frac{-1}{5}\,\overrightarrow{PQ}\times n_0$，
  满足 $n\cdot n_0=0$ 且 $n\cdot(Q-P)=0$；
- 过 $P$ 且法向量为 $n$ 的平面方程为
  $(X-P)\cdot n=0$，即 $x+y+z=0$
  （因为 $P\cdot n=2-1-1=0$）。
-/

/-- 第 6 题给定点 $P=(2,-1,-1)$。 -/
def pointP6 : Fin 3 → ℝ :=
  ![2, -1, -1]

/-- 第 6 题给定点 $Q=(1,0,-1)$。 -/
def pointQ6 : Fin 3 → ℝ :=
  ![1, 0, -1]

/-- 已知平面 $2x+3y-5z+6=0$ 的法向量 $(2,3,-5)$。 -/
def normalGiven6 : Fin 3 → ℝ :=
  ![2, 3, -5]

/-- 所求平面 $x+y+z=0$ 的法向量 $(1,1,1)$。 -/
def normal6 : Fin 3 → ℝ :=
  ![1, 1, 1]

/-- 平面 $x+y+z=0$ 的点集。 -/
def plane6 : Set (Fin 3 → ℝ) :=
  {X : Fin 3 → ℝ | X 0 + X 1 + X 2 = 0}

/-- $\mathbb R^3$ 向量的标准内积。 -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

end

end awesome_exams.ma127.midterm.y2019_spring.p6
