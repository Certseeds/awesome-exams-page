module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_6

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-6

原题面：设 $X\sim N(\mu,\sigma_1^2)$、$Y\sim N(2\mu,\sigma_2^2)$，
$X$ 与 $Y$ 独立。若 $P(X-Y\ge1)=\frac12$，则
$\mu=\underline{\quad\quad\quad}$。

答案：$-1$。独立正态变量之差 $X-Y$ 仍为正态，其均值为
$\mu-2\mu=-\mu$、方差为 $\sigma_1^2+\sigma_2^2$。
正态分布关于均值对称，$P(X-Y\ge1)=\frac12$ 说明 $1$ 是其中位数，
故 $-\mu=1$，即 $\mu=-1$。
-/

/-- 填空题 2-6：若独立正态变量满足
$P(X-Y\ge1)=1/2$（方差非退化），则 $\mu=-1$。 -/
abbrev p2_6_stmt : Prop :=
  ∀ (mu : ℝ) (v1 v2 : ℝ≥0), 0 < v1 → 0 < v2 →
    (normalPair26 mu v1 v2).real {p : ℝ × ℝ | 1 ≤ p.1 - p.2} = 1 / 2 →
    mu = -1

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_6
