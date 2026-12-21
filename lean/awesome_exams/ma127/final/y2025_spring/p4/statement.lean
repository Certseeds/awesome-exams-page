module

public import awesome_exams.ma127.final.y2025_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p4

@[expose] public section

/-!
# MA127 2025 春 期末 第四题

题面：判断下列级数是绝对收敛、条件收敛还是发散，并说明理由：
(1) $\displaystyle\sum_{n=1}^{\infty}\frac{(-1)^n n^3}{2^n}$；
(2) $\displaystyle\sum_{n=2}^{\infty}(-1)^{n+1}\frac{1}{n\ln n}$。

独立核算：

- (1) 绝对值通项 $b_n=\frac{n^3}{2^n}$，相邻项之比
  $\frac{b_{n+1}}{b_n}=\frac{(n+1)^3}{2n^3}\to\frac12<1$
  （根值判别法同样给出 $\sqrt[n]{b_n}\to\frac12<1$），
  故绝对值级数收敛，原级数绝对收敛（从而收敛）。
- (2) 绝对值级数 $\sum_{n=2}^\infty\frac1{n\ln n}$ 由积分判别法发散：
  $\int_2^\infty\frac{dx}{x\ln x}=\lim_{R\to\infty}\ln\ln R=\infty$
  （或由柯西凝聚判别法得到 $\sum 1/(n\ln 2)$ 发散）。
  原级数交错，$\frac1{n\ln n}$ 对 $n\ge2$ 正、单调递减且趋于 $0$，
  由 Leibniz 判别法收敛。故级数 (2) 条件收敛。

参考答案两小问结论与推导一致。
-/

/-- 4-1 题：级数 $\sum_{n=1}^{\infty}\frac{(-1)^n n^3}{2^n}$ 绝对收敛。 -/
abbrev p4_1_stmt : Prop :=
  AbsolutelyConverges4 term41

/-- 4-2 题：级数 $\sum_{n=2}^{\infty}(-1)^{n+1}\frac{1}{n\ln n}$ 条件收敛。 -/
abbrev p4_2_stmt : Prop :=
  ConditionallyConverges4 term42

/-- 第四题：两小问的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma127.final.y2025_spring.p4
