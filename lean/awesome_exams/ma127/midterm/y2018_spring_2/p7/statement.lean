module

public import awesome_exams.ma127.midterm.y2018_spring_2.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p7

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第七题

原题面：求函数 $(1+x)^{1/2}$ 的二项级数的前四项。

答案：**$1+\dfrac12 x-\dfrac18 x^2+\dfrac1{16}x^3$**（$|x|<1$）。
由二项级数
$$(1+x)^{m}=1+\sum_{k=1}^{\infty}\binom{m}{k}x^k,
\qquad \binom{m}{k}=\frac{m(m-1)\cdots(m-k+1)}{k!},$$
取 $m=\frac12$ 得前四项系数
$$\binom{1/2}{0}=1,\quad
  \binom{1/2}{1}=\frac12,\quad
  \binom{1/2}{2}=-\frac18,\quad
  \binom{1/2}{3}=\frac1{16}.$$
等价地，$f_7^{(k)}(0)$ 依次为
$1,\frac12,-\frac14,\frac38$，除以 $k!$ 得上述系数。

形式化约定：用 `f7 x = Real.sqrt (1 + x)` 表示 $(1+x)^{1/2}$；
命题断言其前四项 Maclaurin 多项式 `maclaurin7`（即二项级数前四项）
恒等于 $1+\frac{x}{2}-\frac{x^2}{8}+\frac{x^3}{16}$。
-/

/-- 第 7 题：$(1+x)^{1/2}$ 的二项级数前四项为
$1+\frac{x}{2}-\frac{x^2}{8}+\frac{x^3}{16}$。 -/
abbrev p7_stmt : Prop :=
  ∀ x : ℝ, maclaurin7 x = 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16

end

end awesome_exams.ma127.midterm.y2018_spring_2.p7
