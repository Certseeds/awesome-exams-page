module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_5

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-5

原题面：
$\displaystyle\sum_{n=1}^{\infty}\frac{n}{2^n(n+1)!}
=\underline{\quad\quad\quad}$。

答案：$2-e^{1/2}$（无答案文件，主代理演算核定）。
由 $\frac{n}{(n+1)!}=\frac1{n!}-\frac1{(n+1)!}$，
$$\sum_{n=1}^{\infty}\frac{n}{2^n(n+1)!}
 =\sum_{n=1}^{\infty}\frac1{2^nn!}
  -\sum_{n=1}^{\infty}\frac1{2^n(n+1)!}
 =(e^{1/2}-1)-2(e^{1/2}-1-\tfrac12)
 =2-e^{1/2}.$$

形式化约定：命题用 `HasSum` 断言从 $n=1$ 起的级数（以 `n+1`
移位写成 $n\ge0$）收敛到 `2 - Real.exp (1/2)`。
-/

/-- 第 2-5 题：
$\displaystyle\sum_{n=1}^{\infty}\frac{n}{2^n(n+1)!}=2-e^{1/2}$。 -/
abbrev p2_5_stmt : Prop :=
  HasSum
    (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) /
        ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 2) : ℝ)))
    (2 - Real.exp (1 / 2))

end

end awesome_exams.ma127.midterm.y2025_spring.p2_5
