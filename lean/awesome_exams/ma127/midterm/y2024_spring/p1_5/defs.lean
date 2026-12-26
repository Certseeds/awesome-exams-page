module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_5

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-5 的给定对象

原题面：如果 $\sum_{n=1}^{\infty}u_n$ 收敛，考察下面四个级数：
$$\sum_{n=1}^{\infty}(u_n+u_{n+1})^2,\quad
  \sum_{n=1}^{\infty}\frac{u_n^2}{n},\quad
  \sum_{n=1}^{\infty}u_{2n-1}u_{2n},\quad
  \sum_{n=1}^{\infty}(u_n+2u_{n+1}).$$
问其中必收敛的级数有几个。

答案：**(A) 1**。只有第四个级数对任意收敛级数 $\sum u_n$ 都收敛：
$$\sum_{n=1}^{N}(u_n+2u_{n+1})
  =3\sum_{n=1}^{N}u_n+2u_{N+1}-2u_1,$$
由 $u_{N+1}\to0$ 知其收敛。其余三个都有反例（配对抵消、交替对数、
配对 $c_k,-c_k$ 等），见 `statement.lean` 的模块注释。

这里把 $n\ge1$ 的 $u_n$ 以 `u (n - 1)` 表示，即 `u : ℕ → ℝ` 的 `u k`
对应原题中的 $u_{k+1}$；级数收敛按通常部分和极限语义
`SummationFilter.conditional ℕ` 表示。
-/

/-- 第 1-5 题中第 1 个级数 $\sum (u_n+u_{n+1})^2$ 的通项
（`u k` 对应 $u_{k+1}$）。 -/
noncomputable def term15_1 (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (u n + u (n + 1)) ^ 2

/-- 第 1-5 题中第 2 个级数 $\sum u_n^2/n$ 的通项。 -/
noncomputable def term15_2 (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (u n) ^ 2 / ((n + 1 : ℕ) : ℝ)

/-- 第 1-5 题中第 3 个级数 $\sum u_{2n-1}u_{2n}$ 的通项。 -/
noncomputable def term15_3 (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u (2 * n) * u (2 * n + 1)

/-- 第 1-5 题中第 4 个级数 $\sum (u_n+2u_{n+1})$ 的通项。 -/
noncomputable def term15_4 (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n + 2 * u (n + 1)

/-- 实数列 $u$ 对应的级数 $\sum u_n$ 按通常部分和意义收敛。 -/
noncomputable def condSum15 (u : ℕ → ℝ) : Prop :=
  Summable u (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.midterm.y2024_spring.p1_5
