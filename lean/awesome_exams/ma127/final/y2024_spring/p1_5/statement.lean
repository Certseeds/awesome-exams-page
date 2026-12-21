module

public import awesome_exams.ma127.final.y2024_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_5

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-5

题面：下列哪项必然正确？

- (A) 若 $a_n>0$ 且 $\lim\limits_{n\to\infty}n^2(e^{1/n}-1)a_n=2$，
  则 $\sum_{n=1}^\infty a_n$ 收敛；
- (B) 若 $a_n>0$ 且 $\dfrac{a_{n+1}}{a_n}<1\ (n=1,2,\cdots)$，
  则 $\sum_{n=1}^\infty a_n$ 收敛；
- (C) 若 $\lim\limits_{n\to\infty}a_nb_n=1$，则
  $\sum_{n=1}^\infty a_n$ 与 $\sum_{n=1}^\infty b_n$ 至少有一个发散；
- (D) 若 $\sum_{n=1}^\infty a_n$ 收敛，则
  $\sum_{n=1}^\infty a_na_{n+1}$ 收敛。

独立核算：正确选项为 (C)。

- (A) 反例：$a_n=\dfrac{2}{n^2(e^{1/n}-1)}$，则
  $n^2(e^{1/n}-1)a_n=2$，但 $a_n\sim 2/n$，级数发散；
- (B) 反例：$a_n=1/n$，比值 $n/(n+1)<1$，但调和级数发散；
- (C) 若两级数都收敛，则 $a_n\to0$、$b_n\to0$，从而 $a_nb_n\to0$，
  与 $\lim a_nb_n=1$ 矛盾，故至少一个发散；
- (D) 反例：$a_n=(-1)^n/\sqrt n$ 收敛，但
  $a_na_{n+1}=-1/\sqrt{n(n+1)}$，绝对值级数发散。

命题将 (A)(B)(D) 反例存在性与 (C) 的普遍断言合取。
-/

/-- 1-5 题：(A)(B)(D) 均存在反例，而 (C) 恒成立。 -/
abbrev p1_5_stmt : Prop :=
  CounterexampleA15 ∧ CounterexampleB15 ∧ StatementC15 ∧ CounterexampleD15

end

end awesome_exams.ma127.final.y2024_spring.p1_5
