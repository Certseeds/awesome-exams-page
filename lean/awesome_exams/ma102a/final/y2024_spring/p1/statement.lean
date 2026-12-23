module

public import awesome_exams.ma102a.final.y2024_spring.p1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2024 春 期末 第 1 题

题面：设函数 $y=y(x)$ 和 $z=z(x)$ 由方程组
$$x^3+y^3+z^3-3xyz=b,\qquad x+y+z=a$$
确定，其中 $a,b$ 为常数且 $b\ne0$（注：原卷第一式写作 $x^3+y^3+z^3=3xyz$，已补充 $b\ne0$），
求 $\frac{dy}{dx}$ 和 $\frac{dz}{dx}$。

形式化约定：

- 原题第一个方程（即 $b=0$ 情形）在实数上退化：满足两个方程时
  $(y-z)(x+y+z)=0$，从而关于 $(y,z)$ 的 Jacobi 行列式恒为零。为避免命题空真，
  形式化引入非零参数 $b$，把第一个方程一般化为
  $x^3+y^3+z^3-3xyz=b$；证明中仍只用该参数化为常数的求导性质；
- `SatisfiesSystem a b y z x` 表示 $y,z$ 在 $x$ 的某邻域内满足上述两方程
  （第一式取 $b$ 参数化）；命题前提另含 $b\ne0$；
- `HasDerivAt y dy x`、`HasDerivAt z dz x` 表示 $y,z$ 在 $x$ 处可微且导数分别为
  `dy`、`dz`；
- `jacobian y z x ≠ 0` 表示关于 $(y,z)$ 的 Jacobi 行列式非零，从而隐函数求导的线性方程组
  可解；
- 结论为 $y'(x)=\dfrac{z(x)-x}{y(x)-z(x)}$，
  $z'(x)=\dfrac{x-y(x)}{y(x)-z(x)}$。
-/

/-- 第 1 题：由给定方程组所确定的隐函数 $y(x),z(x)$ 的导数公式。 -/
abbrev p1_stmt : Prop :=
  ∀ (a b : ℝ) (y z : ℝ → ℝ) (x dy dz : ℝ),
    b ≠ 0 →
    SatisfiesSystem a b y z x →
    HasDerivAt y dy x →
    HasDerivAt z dz x →
    jacobian y z x ≠ 0 →
    dy = (z x - x) / (y x - z x) ∧ dz = (x - y x) / (y x - z x)

end

end awesome_exams.ma102a.final.y2024_spring.p1
