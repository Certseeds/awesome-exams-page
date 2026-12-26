module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_4

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-4

原题面：设 $0\le a_n\le1/n$（$n=1,2,\dots$），下列哪项级数必收敛？
(A) $\displaystyle\sum_{n=1}^\infty(-1)^n\frac{a_n}{(1+\ln n)^2}$；
(B) $\displaystyle\sum_{n=1}^\infty(-1)^na_n$；
(C) $\displaystyle\sum_{n=1}^\infty a_n$；
(D) $\displaystyle\sum_{n=1}^\infty(-1)^n\frac{a_n}{1+\ln n}$。

答案：**(A)**。由
$$\left|(-1)^n\frac{a_n}{(1+\ln n)^2}\right|
 \le\frac{1}{n(1+\ln n)^2},$$
而 $\int_1^\infty\frac{dx}{x(1+\ln x)^2}
 =\left[-\frac1{1+\ln x}\right]_1^\infty=1$ 收敛，
故 (A) 绝对收敛。
其余选项均有反例：取 $a_n=\frac{(-1)^n+1}{2n}$ 使 (B)、(D) 发散，
取 $a_n=\frac1n$ 使 (C) 发散。

形式化约定：
- 级数从 $n=1$ 起，故用 `a (n + 1)` 表示 $a_{n+1}$；
- 命题断言对任意满足 $0\le a_{n+1}\le1/(n+1)$ 的实数列 $a$，
  级数 $\sum(-1)^{n+1}a_{n+1}/(1+\ln(n+1))^2$ 的绝对值级数可和
  （即绝对收敛，从而收敛）。
-/

/-- 第 1-4 题（正确选项 A）：若 $0\le a_n\le1/n$，则
$\sum_{n\ge1}(-1)^n a_n/(1+\ln n)^2$ 绝对收敛。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ n : ℕ, 0 ≤ a (n + 1) ∧ a (n + 1) ≤ 1 / ((n + 1 : ℕ) : ℝ)) →
      Summable (fun n : ℕ =>
        |(-1 : ℝ) ^ (n + 1) * a (n + 1) /
          (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2|)

end

end awesome_exams.ma127.midterm.y2023_spring.p1_4
