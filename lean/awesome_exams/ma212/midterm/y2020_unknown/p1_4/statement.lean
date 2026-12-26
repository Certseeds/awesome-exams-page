module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-4

原题面：设随机变量 $X_1,X_2$ 的分布函数分别为 $F_1(x),F_2(x)$。为使
$F(x)=aF_1(x)-bF_2(x)$ 成为某个随机变量的分布函数，下列哪组
$a,b$ 可行？(A) $a=\frac35,b=-\frac25$；(B) $a=\frac23,b=\frac23$；
(C) $a=-\frac12,b=\frac32$；(D) $a=\frac12,b=\frac32$。

答案：(A)。此时 $F(x)=\frac35F_1(x)+\frac25F_2(x)$ 为凸组合，
仍满足分布函数的全部性质（单调、右连续、极限 $0$ 与 $1$）。
另外三组使 $F(+\infty)=a-b\in\{0,-2,-1\}$，均不等于 $1$。
-/

/-- 选择题 1-4：选项 (A)（$a=3/5,\ b=-2/5$）使
$aF_1-bF_2$ 仍为分布函数。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (F1 F2 : ℝ → ℝ),
    IsCDF14 F1 → IsCDF14 F2 →
      IsCDF14 (fun x : ℝ => (3 / 5) * F1 x - (-(2 / 5)) * F2 x)

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_4
