module

public import awesome_exams.ma127.midterm.y2023_spring.p6.defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p6

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2023 春 期中 第六题

原题面：设 $a,b$ 为实数且 $0<b<a<1$。
- 6-1：判断级数
$$\frac{a}{\sqrt{(1+a)(1+b)}}
 +\frac{b^2}{\sqrt{(1+a^2)(1+b^2)}}
 +\frac{a^3}{\sqrt{(1+a^3)(1+b^3)}}
 +\cdots+\frac{C_n}{\sqrt{(1+a^n)(1+b^n)}}+\cdots$$
（$n$ 奇时 $C_n=a^n$，$n$ 偶时 $C_n=b^n$）收敛还是发散，并说明理由；
- 6-2：求 $\displaystyle\lim_{n\to\infty}
  \left(\frac{a^n}{n^2}+\frac{b^n}{n}\right)^{1/n}$。

答案：
- 6-1：**收敛**。由 $0<C_n\le a^n$ 且分母大于 $1$，
  $0<u_n\le a^n$，与收敛的几何级数 $\sum a^n$ 比较即得；
- 6-2：极限为 $a$。由
  $\frac{a^n}{n^2}\le\frac{a^n}{n^2}+\frac{b^n}{n}\le\frac{2a^n}{n}$
  夹逼，开 $n$ 次根后两端均趋于 $a$。

形式化约定：
- `term61`,`term62` 见 `defs.lean`，已用下标移位 $m=n+1$ 对齐原题
  从 $n=1$ 起的下标；
- 6-1 因各项为正，用 `Summable` 表示收敛（绝对收敛）；
- 6-2 用 `Tendsto ... atTop (𝓝 a)` 表示极限为 $a$，
  指数用实幂 `x ^ (1/m)`（`Real.rpow`）表示。
-/

/-- 第 6-1 题：在 $0<b<a<1$ 下级数 $\sum u_n$ 收敛（正项，绝对收敛）。 -/
abbrev p6_1_stmt : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → a < 1 →
    Summable (fun n : ℕ => term61 a b n)

/-- 第 6-2 题：$\lim_{n\to\infty}
\left(\frac{a^n}{n^2}+\frac{b^n}{n}\right)^{1/n}=a$。 -/
abbrev p6_2_stmt : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → a < 1 →
    Tendsto
      (fun n : ℕ => term62 a b n ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 a)

end

end awesome_exams.ma127.midterm.y2023_spring.p6
