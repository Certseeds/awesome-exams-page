module

public import awesome_exams.ma127.final.y2025_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-4

题面：
$$\lim_{(x,y)\to(0,0)}\frac{\sin(x^4y^2)}{(x^4+y^2)^2}=?$$

- (A) $0$；
- (B) $1$；
- (C) $\frac{1}{2}$；
- (D) 极限不存在。

独立核算：沿路径 $y=0$（$x\ne0$）函数恒为 $0$，故沿该路径极限为 $0$；
沿路径 $(x,y)=(t,t^2)$（$t\ne0$），有 $x^4=y^2=t^4$，于是函数值为
$$\frac{\sin(t^8)}{(2t^4)^2}=\frac{\sin(t^8)}{4t^8}\longrightarrow\frac14
\quad(t\to0).$$
两条路径极限不同，故二重极限不存在，正确选项为 (D)。

极限按去心邻域 $\mathbb R^2\setminus\{(0,0)\}$ 上的极限理解，
使用 `𝓝[≠] ((0 : ℝ), (0 : ℝ))`，不受原点处 Lean 总除法值的影响。
-/

/-- 1-4 题：该二重去心极限不存在（选项 (D)）。 -/
abbrev p1_4_stmt : Prop :=
  ¬ ∃ L : ℝ, Tendsto f14 (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

end

end awesome_exams.ma127.final.y2025_spring.p1_4
