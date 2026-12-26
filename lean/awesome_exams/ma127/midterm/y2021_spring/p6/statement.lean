module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p6

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2021 春 期中 第六题（二元极限）

原题面：求下列极限，若存在则求值，否则说明不存在：
- 6-1：$\lim_{(x,y)\to(0,0)}\dfrac{xy}{\sqrt{x^2+y^2}}$；
- 6-2：$\lim_{(x,y)\to(0,0)}\dfrac{xy^3+2x^2y^4}{x^2+y^6}$。

答案：
- 6-1：极限为 $0$。由 $|xy|/\sqrt{x^2+y^2}\le|x|$（或极坐标）夹逼即得；
- 6-2：极限不存在。沿路径 $x=ky^3$ 得极限
  $\frac{k}{k^2+1}$，例如 $k=0$ 得 $0$、$k=1$ 得 $1/2$，
  与路径有关。

形式化约定：
- 二元极限按乘积空间 $\mathbb R^2$ 的拓扑，用去心邻域
  `𝓝[≠] (0,0)`；
- 6-1 断言极限为 $0$；
- 6-2 断言不存在任何极限 $L$。
-/

/-- 第 6-1 题：$\lim_{(x,y)\to(0,0)}\frac{xy}{\sqrt{x^2+y^2}}=0$。 -/
abbrev p6_1_stmt : Prop :=
  Tendsto
    (fun p : ℝ × ℝ => p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ))

/-- 第 6-2 题：$\lim_{(x,y)\to(0,0)}\frac{xy^3+2x^2y^4}{x^2+y^6}$ 不存在。 -/
abbrev p6_2_stmt : Prop :=
  ¬ ∃ L : ℝ,
    Tendsto
      (fun p : ℝ × ℝ =>
        (p.1 * p.2 ^ 3 + 2 * p.1 ^ 2 * p.2 ^ 4) / (p.1 ^ 2 + p.2 ^ 6))
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

end

end awesome_exams.ma127.midterm.y2021_spring.p6
