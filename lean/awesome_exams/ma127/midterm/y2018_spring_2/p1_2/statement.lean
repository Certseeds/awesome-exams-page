module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_2

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-2

原题面：判断级数
$$\sum_{n=1}^{\infty}\frac{1}{n(\ln n)^2}$$
绝对收敛、收敛还是发散。

答案：**收敛且绝对收敛**。令 $f(x)=\dfrac{1}{x(\ln x)^2}$，
其在 $x\ge 2$ 上正且单调递减，且
$$\int_2^\infty\frac{dx}{x(\ln x)^2}
  \overset{u=\ln x}{=}\int_{\ln 2}^\infty\frac{du}{u^2}$$
收敛（$p=2>1$）；由积分判别法 $\sum_{n=2}^\infty\frac{1}{n(\ln n)^2}$
收敛，又通项为正故绝对收敛。

形式化约定：题面 $n=1$ 项因 $\ln 1=0$ 无定义，`term12` 从 $n=2$ 起平移；
命题断言级数收敛且绝对收敛（`series12 ∧ absSeries12`）。
-/

/-- 第 1-2 题：级数 $\sum_{n=1}^{\infty}\frac{1}{n(\ln n)^2}$
收敛且绝对收敛。 -/
abbrev p1_2_stmt : Prop :=
  series12 ∧ absSeries12

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_2
