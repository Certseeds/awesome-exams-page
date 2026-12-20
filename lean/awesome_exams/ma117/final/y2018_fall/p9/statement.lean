module

public import awesome_exams.ma117.final.y2018_fall.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p9

@[expose] public section

/-!
# MA117 2018 秋 期末 第九题（牛顿法）

原题面：The graphs of $y=x(1-x)$ and $y=2x-1$ ($x>0$) intersect at
one point $x=r$. Use Newton's method to estimate the value of $r$
starting with $x_0=1$ and find $x_2$.

计算：
- 交点方程 $x(1-x)=2x-1$ 等价于 $x^2+x-1=0$，其正根为
  $$r=\frac{\sqrt5-1}{2}\approx0.618034.$$
- 取 $f(x)=x^2+x-1$，$f'(x)=2x+1$，牛顿迭代为
  $$x_{n+1}=x_n-\frac{x_n^2+x_n-1}{2x_n+1}
    =\frac{x_n^2+1}{2x_n+1}.$$
- 由 $x_0=1$ 得
  $$x_1=\frac{1^2+1}{2\cdot1+1}=\frac23,$$
  $$x_2=\frac{(2/3)^2+1}{2\cdot(2/3)+1}
    =\frac{13/9}{7/3}=\frac{13}{21}\approx0.619048.$$

形式化约定：

- 多项式 `poly`、牛顿迭代步 `newtonStep`（以 `deriv poly x` 定义导数 $f'(x)$）、
  $x_0,x_1,x_2$ 及正根 $r$ 均定义在 `defs.lean` 中；
- 命题断言 `x0 = 1`、`x1 = 2/3`、`x2 = 13/21`，以及 $r=(\sqrt5-1)/2$、
  $r>0$、$r$ 满足交点方程 $r(1-r)=2r-1$，且正交点唯一（`∃! x : ℝ, 0 < x ∧ poly x = 0`）；
- 牛顿法题面只要求算到 $x_2$，故无须断言极限收敛误差估计。
-/

/-- 第 9 题：交点正根 $r=(\sqrt5-1)/2>0$ 是唯一正交点并满足 $r(1-r)=2r-1$，
且由 $x_0=1$ 作牛顿迭代得 $x_1=2/3$、$x_2=13/21$。 -/
abbrev p9_stmt : Prop :=
  x0 = 1 ∧
  x1 = 2 / 3 ∧
  x2 = 13 / 21 ∧
  r = (Real.sqrt 5 - 1) / 2 ∧
  0 < r ∧
  r * (1 - r) = 2 * r - 1 ∧
  (∃! x : ℝ, 0 < x ∧ poly x = 0)

end

end awesome_exams.ma117.final.y2018_fall.p9
