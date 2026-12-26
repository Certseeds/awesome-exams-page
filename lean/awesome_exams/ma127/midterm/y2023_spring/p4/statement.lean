module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p4

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2023 春 期中 第四题（二元极限）

原题面：判断下列极限是否存在，若存在求出极限值，否则说明理由：
- 4-1：$\displaystyle\lim_{(x,y)\to(0,0)}
  \frac{y^2\sin^2 x}{x^4+y^4}$；
- 4-2：$\displaystyle\lim_{(x,y)\to(0,0)}
  \frac{2xy}{\sqrt{x^2+2y^2}}$。

答案：
- 4-1：**极限不存在**。沿 $y=kx$（$k\ne0$）得
  $\frac{k^2x^2\sin^2x}{x^4+k^4x^4}\to\frac{k^2}{1+k^4}$，
  结果依赖 $k$（如 $k=1$ 为 $1/2$，$k\to\infty$ 趋于 $0$）；
- 4-2：**极限为 $0$**。由
  $\left|\frac{2xy}{\sqrt{x^2+2y^2}}\right|\le2|y|\to0$ 夹逼即得。

形式化约定：
- 二元极限按乘积空间 $\mathbb R^2$ 的拓扑，用去心邻域
  `𝓝[≠] (0,0)`；
- 4-1 断言不存在任何极限 $L$；
- 4-2 断言极限为 $0$。
-/

/-- 第 4-1 题：$\lim_{(x,y)\to(0,0)}
\frac{y^2\sin^2 x}{x^4+y^4}$ 不存在。 -/
abbrev p4_1_stmt : Prop :=
  ¬ ∃ L : ℝ,
    Tendsto
      (fun p : ℝ × ℝ => p.2 ^ 2 * Real.sin p.1 ^ 2 / (p.1 ^ 4 + p.2 ^ 4))
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

/-- 第 4-2 题：$\lim_{(x,y)\to(0,0)}
\frac{2xy}{\sqrt{x^2+2y^2}}=0$。 -/
abbrev p4_2_stmt : Prop :=
  Tendsto
    (fun p : ℝ × ℝ => 2 * p.1 * p.2 / Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2))
    (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ))

end

end awesome_exams.ma127.midterm.y2023_spring.p4
