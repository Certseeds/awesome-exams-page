module

public import awesome_exams.ma212.midterm.y2021_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-6

原题面：设随机变量 $Y$ 服从参数为 $1$ 的指数分布。若常数 $a>0$，
则 $P\{Y\le a+1\mid Y>a\}=\underline{\quad\quad\quad}$。

独立核算与答案：由指数分布的无记忆性（或直接计算），
$$P(Y\le a+1\mid Y>a)
=\frac{P(a<Y\le a+1)}{P(Y>a)}
=\frac{e^{-a}-e^{-(a+1)}}{e^{-a}}=1-e^{-1}.$$
故填 $1-e^{-1}$。
-/

/-- 填空题 2-6：$Y\sim\mathrm{EXP}(1)$、$a>0$ 时
$P(Y\le a+1\mid Y>a)=1-e^{-1}$。 -/
abbrev p2_6_stmt : Prop :=
  IsProbabilityMeasure expMeasure26 ∧
    ∀ a : ℝ, 0 < a →
      condProb26 (Set.Ioc a (a + 1)) (Set.Ioi a) = 1 - Real.exp (-1)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_6
