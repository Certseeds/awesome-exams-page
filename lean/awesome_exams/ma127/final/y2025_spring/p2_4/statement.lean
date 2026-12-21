module

public import awesome_exams.ma127.final.y2025_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-4

题面：
$\lim\limits_{x\to0}\dfrac{e^{-x-\frac{x^2}{2}}-1+2x-\sin x}{x^3}
=\underline{\quad\quad\quad}$。

独立核算：展开 $t=-x-\frac{x^2}{2}$，
$$e^{-x-x^2/2}
 =1+\left(-x-\frac{x^2}{2}\right)
  +\frac12\left(x+\frac{x^2}{2}\right)^2
  +\frac16\left(-x-\frac{x^2}{2}\right)^3+O(x^4)
 =1-x+\frac{x^3}{3}+O(x^4),$$
而 $\sin x=x-\frac{x^3}{6}+O(x^5)$，故分子为
$$\left(1-x+\frac{x^3}{3}\right)-1+2x-\left(x-\frac{x^3}{6}\right)
 +O(x^4)=\frac{x^3}{2}+O(x^4).$$
于是极限为 $\frac12$。

极限按 $x\to0$ 的去心极限理解，使用去心邻域 `𝓝[≠] (0 : ℝ)`；
这避免了 Lean 中 `f24 0 = 0/0 = 0` 的总值对完整邻域极限的干扰。
-/

/-- 2-4 题：该去心极限等于 $\frac{1}{2}$。 -/
abbrev p2_4_stmt : Prop :=
  Tendsto f24 (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2))

end

end awesome_exams.ma127.final.y2025_spring.p2_4
