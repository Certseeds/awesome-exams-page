module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_5

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-5

原题面：判断级数
$$\sum_{n=1}^{\infty}(-1)^n\bigl(\sqrt{n^2+1}-n\bigr)$$
绝对收敛、收敛还是发散。

答案：**条件收敛**。记 $u_n=\sqrt{n^2+1}-n>0$，则
$$u_n=\frac{1}{\sqrt{n^2+1}+n}$$
关于 $n$ 单调递减且趋于 $0$，由交错级数判别法 $\sum(-1)^n u_n$ 收敛。
但 $\sum u_n$ 与 $\sum 1/n$ 同敛散（
$u_n/(1/n)=n/(\sqrt{n^2+1}+n)\to 1/2$），而 $\sum 1/n$ 发散，
故绝对值级数发散，原级数条件收敛。

形式化约定：命题断言级数按部分和意义收敛但不绝对收敛
（`series15 ∧ ¬ absSeries15`）。
-/

/-- 第 1-5 题：级数
$\sum_{n=1}^{\infty}(-1)^n(\sqrt{n^2+1}-n)$ 条件收敛。 -/
abbrev p1_5_stmt : Prop :=
  series15 ∧ ¬ absSeries15

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_5
