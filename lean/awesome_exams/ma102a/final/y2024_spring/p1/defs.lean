module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2024 春 期末 第 1 题的给定对象

原题给定的隐函数方程组为
$$F_1(x,y,z)=x^3+y^3+z^3-3xyz=0,\qquad F_2(x,y,z)=x+y+z-a=0.$$
由于原方程组在实数上退化，形式化引入参数 $b$，将第一个方程一般化为
$F_1(b,x,y,z)=x^3+y^3+z^3-3xyz-b=0$；$b=0$ 即原题情形。
-/

/-- 第 1 题第一个方程的一般化左端
$F_1(b,x,y,z)=x^3+y^3+z^3-3xyz-b$；取 $b=0$ 即原题方程。 -/
def F1 (b x y z : ℝ) : ℝ :=
  x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z - b

/-- 第 1 题的第二个方程左端 $F_2(x,y,z)=x+y+z-a$。 -/
def F2 (a x y z : ℝ) : ℝ :=
  x + y + z - a

/-- 函数 $y,z$ 在 $x$ 的某邻域内满足一般化后的方程组
$F_1(b,t,y(t),z(t))=0$ 与 $F_2(a,t,y(t),z(t))=0$。 -/
def SatisfiesSystem (a b : ℝ) (y z : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 x, F1 b t (y t) (z t) = 0 ∧ F2 a t (y t) (z t) = 0

/-- 方程组关于 $(y,z)$ 的 Jacobi 行列式（略去非零常数因子 $3$）：
$$(y-z)(x+y+z).$$ -/
def jacobian (y z : ℝ → ℝ) (x : ℝ) : ℝ :=
  (y x - z x) * (x + y x + z x)

end

end awesome_exams.ma102a.final.y2024_spring.p1
