module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p13

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2019 春 期末 第 13 题

原题面：数列 $\{a_n\}$、$\{b_n\}$ 满足
$0<a_n<\pi/2$，$0<b_n<\pi/2$，且
$$\cos a_n-a_n=\cos b_n,\qquad n=1,2,3,\cdots.$$
又级数 $\sum_{n=1}^{\infty}b_n$ 收敛。证明
$\lim_{n\to\infty}a_n=0$。

证明思路：
- 由 $a_n>0$ 得 $\cos b_n=\cos a_n-a_n<\cos a_n$；
- 在 $(0,\pi/2)$ 上余弦严格递减，故 $a_n<b_n$；
- 由 $\sum b_n$ 收敛及 $b_n>0$，得 $b_n\to0$；
- 由 $0<a_n<b_n$ 夹逼得 $a_n\to0$。

形式化约定：
- 用 `a b : ℕ → ℝ` 表示两个数列，并以 `a (n+1)`, `b (n+1)` 对应题面的
  $a_n,b_n$（$n\ge1$）；
- 条件逐项写成 $0<a_{n+1}<\pi/2$、$0<b_{n+1}<\pi/2$ 及
  $\cos a_{n+1}-a_{n+1}=\cos b_{n+1}$；
- 级数收敛用 `Summable (fun n : ℕ => b (n+1))`；
- 结论为 `Tendsto (fun n : ℕ => a (n + 1)) atTop (𝓝 0)`。
-/

/-- 第 13 题：若 $0<a_n,b_n<\pi/2$，
$\cos a_n-a_n=\cos b_n$ 且 $\sum_{n=1}^{\infty}b_n$ 收敛，
则 $\lim_{n\to\infty}a_n=0$。 -/
abbrev p13_stmt : Prop :=
  ∀ a b : ℕ → ℝ,
    (∀ n : ℕ,
      0 < a (n + 1) ∧ a (n + 1) < Real.pi / 2 ∧
        0 < b (n + 1) ∧ b (n + 1) < Real.pi / 2) →
    (∀ n : ℕ,
      Real.cos (a (n + 1)) - a (n + 1) = Real.cos (b (n + 1))) →
    Summable (fun n : ℕ => b (n + 1)) →
    Tendsto (fun n : ℕ => a (n + 1)) atTop (𝓝 0)

end

end awesome_exams.ma127.final.y2019_spring.p13
