module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_5

@[expose] public section

/-!
# MA127 2023 春 期中 填空题 2-5

原题面：级数
$$S=-\ln2+\frac{\ln^2 2}{2!}+\cdots+
  \frac{(-1)^n\ln^n2}{n!}+\cdots
  =\underline{\quad\quad\quad}.$$

答案：$-\dfrac12$。（题面级数从 $n=1$ 起。）
由 $\displaystyle e^u=\sum_{n=0}^\infty\frac{u^n}{n!}$ 取 $u=-\ln2$：
$$\sum_{n=1}^\infty\frac{(-\ln2)^n}{n!}
 =e^{-\ln2}-1=\frac12-1=-\frac12.$$

**答案表勘误**：试卷答案表把求和写成从 $n=0$ 开始，从而得到
$e^{-\ln2}=\frac12$，并在旁注“原文为 $-1/2$”；按题面首项
$-\ln2$（即从 $n=1$ 起）正确值为 $-\frac12$。本命题按题面建模。

形式化约定：用 `HasSum` 断言从 $n=1$ 起的级数（以 `n+1` 移位）
和为 $-1/2$。
-/

/-- 第 2-5 题：级数 $-\ln2+\frac{\ln^2 2}{2!}-\cdots$
（从 $n=1$ 起）的和为 $-1/2$。 -/
abbrev p2_5_stmt : Prop :=
  HasSum
    (fun n : ℕ =>
      (-1 : ℝ) ^ (n + 1) * (Real.log 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ))
    (-1 / 2 : ℝ)

end

end awesome_exams.ma127.midterm.y2023_spring.p2_5
