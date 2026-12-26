module

public import awesome_exams.ma127.midterm.y2019_spring.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p10

@[expose] public section

/-!
# MA127 2019 春 期中 第十题（Taylor 级数）

原题面：求 $f(x)=\ln(x+\sqrt{x^2+1})$ 在 $x=0$ 处的 Taylor 级数。

答案：
$$f(x)=\sum_{k=0}^{\infty}
  \frac{(-1)^k\binom{2k}{k}}{4^k(2k+1)}x^{2k+1}
  =x-\frac{x^3}{6}+\frac{3x^5}{40}-\frac{5x^7}{112}+\cdots,
  \qquad |x|<1.$$

推导：$f'(x)=\dfrac{1}{\sqrt{1+x^2}}=(1+x^2)^{-1/2}$，
其 Maclaurin 展开为
$\sum_{k\ge0}\binom{-1/2}{k}x^{2k}
 =\sum_{k\ge0}\frac{(-1)^k\binom{2k}{k}}{4^k}x^{2k}$，
逐项积分并用 $f(0)=0$ 即得。

形式化约定：
- 函数 `f10` 与通项 `term10` 见 `defs.lean`；
- 命题用 `HasSum (fun k => term10 x k) (f10 x)` 表述，
  在收敛半径内（$|x|<1$）断言级数和等于 $f(x)$。
-/

/-- 第 10 题：$f(x)=\ln(x+\sqrt{x^2+1})$ 在 $|x|<1$ 上的 Taylor 级数
由 `term10` 给出。 -/
abbrev p10_stmt : Prop :=
  ∀ x : ℝ,
    |x| < 1 →
    HasSum (fun k : ℕ => term10 x k) (f10 x)

end

end awesome_exams.ma127.midterm.y2019_spring.p10
