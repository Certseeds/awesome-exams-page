module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_3

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-3

原题面：判断级数
$$\sum_{n=1}^{\infty}\frac{1}{n\sqrt[n]{n}}$$
绝对收敛、收敛还是发散。

答案：**发散**。取 $b_n=1/n$，则
$$\frac{a_n}{b_n}=\frac{1}{\sqrt[n]{n}}\to 1,$$
故 $\sum a_n$ 与 $\sum b_n$ 同敛散；而调和级数 $\sum 1/n$ 发散，
所以 $\sum a_n$ 发散。

形式化约定：命题断言该级数按部分和意义不收敛（`¬ series13`）。
-/

/-- 第 1-3 题：级数 $\sum_{n=1}^{\infty}\frac{1}{n\sqrt[n]{n}}$ 发散。 -/
abbrev p1_3_stmt : Prop :=
  ¬ series13

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_3
