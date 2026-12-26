module

public import awesome_exams.ma212.midterm.y2023_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-3

原题面：随机变量 $X$ 服从参数为 $1$ 的指数分布 $X\sim\mathrm{Exp}(1)$，
$a>0$ 为常数，则 $P(X\le a+1\mid X>a)$ 等于（ ）
(A) $1-e^{-1}$；(B) $e^{-1}$；(C) $1-e^{-a}$；(D) $e^{-a}$。

独立核算与答案：由指数分布的无记忆性，
$$P(X\le a+1\mid X>a)
=\frac{P(a<X\le a+1)}{P(X>a)}
=\frac{e^{-a}-e^{-(a+1)}}{e^{-a}}=1-e^{-1}.$$
故正确选项为 (A)。
-/

/-- 选择题 1-3（选项 (A)）：$X\sim\mathrm{Exp}(1)$、$a>0$ 时
$P(X\le a+1\mid X>a)=1-e^{-1}$。 -/
abbrev p1_3_stmt : Prop :=
  IsProbabilityMeasure exp1Measure13 ∧
    ∀ a : ℝ, 0 < a →
      condProb13 (Set.Iic (a + 1)) (Set.Ioi a) = 1 - Real.exp (-1)

end

end awesome_exams.ma212.midterm.y2023_fall.p1_3
