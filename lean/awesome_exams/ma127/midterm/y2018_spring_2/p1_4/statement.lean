module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_4

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-4

原题面：判断级数
$$\sum_{n=1}^{\infty}\frac{n!(n+1)!(n+2)!}{(3n)!}$$
绝对收敛、收敛还是发散。

答案：**绝对收敛**。由比值判别法
$$\left|\frac{a_{n+1}}{a_n}\right|
 =\frac{(n+1)(n+2)(n+3)}{(3n+1)(3n+2)(3n+3)}\to\frac{1}{27}<1,$$
故级数绝对收敛（通项为正，绝对收敛即收敛）。

形式化约定：命题断言级数收敛且绝对收敛（`series14 ∧ absSeries14`）。
-/

/-- 第 1-4 题：级数
$\sum_{n=1}^{\infty}\frac{n!(n+1)!(n+2)!}{(3n)!}$
绝对收敛。 -/
abbrev p1_4_stmt : Prop :=
  series14 ∧ absSeries14

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_4
