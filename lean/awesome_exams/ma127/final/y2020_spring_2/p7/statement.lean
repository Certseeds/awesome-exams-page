module

public import awesome_exams.ma127.final.y2020_spring_2.p7.defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p7

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）7（解答题）

原题面：求 $f(x)=\dfrac{1}{(1+x)^3}$ 的 Maclaurin 级数。

答案：
$$\frac1{(1+x)^3}
=\sum_{n=0}^{\infty}(-1)^n\frac{(n+1)(n+2)}{2}x^n
=1-3x+6x^2-10x^3+\cdots,\qquad |x|<1.$$

本命题断言对任意满足 $|x|<1$ 的 $x$，该幂级数收敛于
$\dfrac{1}{(1+x)^3}$；而对任意满足 $|x|\ge1$ 的 $x$，该幂级数不收敛
（从而收敛半径精确为 $1$）。
-/

/-- 第 7 题：$\dfrac{1}{(1+x)^3}$ 的 Maclaurin 级数展开式（收敛半径精确为 $1$）。 -/
abbrev p7_stmt : Prop :=
  (∀ x : ℝ, |x| < 1 →
    HasSum (fun n : ℕ => powerSeriesTerm7 x n)
      (1 / (1 + x) ^ 3)) ∧
  (∀ x : ℝ, 1 ≤ |x| →
    ¬ ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, powerSeriesTerm7 x n)
      Filter.atTop (nhds L))

end

end awesome_exams.ma127.final.y2020_spring_2.p7
