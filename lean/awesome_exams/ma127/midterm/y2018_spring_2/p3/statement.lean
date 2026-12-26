module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p3

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第三题

原题面：求函数 $f(x)=(x+1)e^x$ 的 Maclaurin 级数。

答案：
$$f(x)=(x+1)\sum_{n=0}^{\infty}\frac{x^n}{n!}
 =\sum_{n=0}^{\infty}\frac{n+1}{n!}x^n
 =1+2x+\frac{3}{2!}x^2+\frac{4}{3!}x^3+\cdots,$$
即
$$(x+1)e^x=\sum_{n=0}^{\infty}\frac{n+1}{n!}x^n
 =1+\sum_{n=1}^{\infty}
   \left(\frac{1}{(n-1)!}+\frac{1}{n!}\right)x^n .$$

形式化约定：命题断言该幂级数对任意实数 $x$ 按 `HasSum` 收敛到
$(x+1)e^x$（即 $f$ 的 Maclaurin 级数在 $\mathbb R$ 上处处成立）。
-/

/-- 第 3 题：$f(x)=(x+1)e^x$ 的 Maclaurin 级数为
$\sum_{n=0}^{\infty}\frac{n+1}{n!}x^n$，在 $\mathbb R$ 上处处收敛到 $f(x)$。 -/
abbrev p3_stmt : Prop :=
  ∀ x : ℝ,
    HasSum (fun n : ℕ => ((n : ℝ) + 1) / (Nat.factorial n : ℝ) * x ^ n)
      ((x + 1) * Real.exp x)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p3
