module

public import awesome_exams.ma212.final.y2022_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_6

open MeasureTheory ProbabilityTheory
open scoped unitInterval

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-6

题面：已知随机变量 $X$ 服从二项分布 $b(n,p)$，且 $E(X)=2.4$，
$D(X)=1.44$，则二项分布的参数 $n=$ $\underline{\quad\quad\quad}$，
$p=$ $\underline{\quad\quad\quad}$。

独立核算：二项分布满足 $E(X)=np$、$D(X)=np(1-p)$。由题设
$np=\frac{12}{5}$、$np(1-p)=\frac{36}{25}$，两式相除得
$1-p=\frac{36/25}{12/5}=\frac35$，故 $p=\frac25$；
再由 $n\cdot\frac25=\frac{12}{5}$ 得 $n=6$。
检验：$np=6\cdot\frac25=\frac{12}{5}=2.4$，
$np(1-p)=6\cdot\frac25\cdot\frac35=\frac{36}{25}=1.44$。

答案：$n=6$，$p=\dfrac25$。
-/

/-- 第 2-6 题：若 $X\sim b(n,p)$ 且 $E(X)=12/5$、$D(X)=36/25$，
则 $n=6$ 且 $p=2/5$。 -/
abbrev p2_6_stmt : Prop :=
  ∀ (n : ℕ) (p : I),
    mean26 n p = 12 / 5 →
    variance26 n p = 36 / 25 →
    n = 6 ∧ (p : ℝ) = 2 / 5

end

end awesome_exams.ma212.final.y2022_spring.p2_6
