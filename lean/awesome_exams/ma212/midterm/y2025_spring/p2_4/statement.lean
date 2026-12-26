module

public import awesome_exams.ma212.midterm.y2025_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-4

原题面：设 $Y$ 服从参数为 $1$ 的指数分布，$a>0$，
求 $P\{Y\ge a+1\mid Y>a\}$。

独立核算与答案：$P(Y>a)=e^{-a}$、$P(Y\ge a+1)=e^{-(a+1)}$，
故条件概率为 $e^{-(a+1)}/e^{-a}=e^{-1}$。
-/

/-- 填空题 2-4：对任意 $a>0$，
$P(Y\ge a+1\mid Y>a)=e^{-1}$。 -/
abbrev p2_4_stmt : Prop :=
  IsProbabilityMeasure expMeasure24 ∧
    ∀ a : ℝ, 0 < a →
      condProb24 (Set.Ici (a + 1)) (Set.Ioi a) = Real.exp (-1)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_4
