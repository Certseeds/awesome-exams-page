module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_1

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-1

原题面：判断级数
$$\sum_{n=1}^{\infty}\frac{2^n+4^n}{3^n+4^n}$$
绝对收敛、收敛还是发散。

答案：**发散**。通项
$a_n=\dfrac{2^n+4^n}{3^n+4^n}=\dfrac{(1/2)^n+1}{(3/4)^n+1}\to 1$
（$n\to\infty$），不趋于 $0$，故级数发散。

形式化约定：命题断言该级数按部分和意义不收敛（`¬ series11`）。
-/

/-- 第 1-1 题：级数 $\sum_{n=1}^{\infty}\frac{2^n+4^n}{3^n+4^n}$ 发散。 -/
abbrev p1_1_stmt : Prop :=
  ¬ series11

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_1
