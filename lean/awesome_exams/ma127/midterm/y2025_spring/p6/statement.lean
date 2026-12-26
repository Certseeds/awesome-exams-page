module

public import awesome_exams.ma127.midterm.y2025_spring.p6.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p6

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2025 春 期中 第六题

原题面：设数列 $\{a_n\}$ 满足 $a_{n+1}=2-\dfrac1{a_n}$，$a_1=2$。
- 6-1：证明该数列单调递减且有下界；
- 6-2：计算 $\lim_{n\to\infty}a_n$。

答案（无答案文件，主代理演算核定）：
- 6-1：$a_n=\frac{n+1}{n}$（`seq6 n = (n+2)/(n+1)`），
  故 $a_{n+1}\le a_n$ 且 $a_n\ge1$；
- 6-2：$\lim_{n\to\infty}a_n=1$。

形式化约定：
- `seq6` 见 `defs.lean`（`seq6 n` 对应原题 $a_{n+1}$）；
- 6-1 用“对一切 $n$ 有 `seq6 (n+1) ≤ seq6 n`”与
  “对一切 $n$ 有 `1 ≤ seq6 n`”表示；
- 6-2 用 `Tendsto seq6 atTop (𝓝 1)` 表示 $n\to\infty$ 的极限为 $1$。
-/

/-- 第 6-1 题：数列单调递减且有下界 $1$。 -/
abbrev p6_1_stmt : Prop :=
  (∀ n : ℕ, seq6 (n + 1) ≤ seq6 n) ∧ (∀ n : ℕ, 1 ≤ seq6 n)

/-- 第 6-2 题：$\lim_{n\to\infty}a_n=1$。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto seq6 atTop (𝓝 (1 : ℝ))

end

end awesome_exams.ma127.midterm.y2025_spring.p6
