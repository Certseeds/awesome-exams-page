module

public import awesome_exams.ma212.midterm.y2025_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-5

原题面：$P(X=1)=0.6$、$P(X=0)=0.4$；$X=1$ 时 $Y\sim U(0,2)$，
$X=0$ 时 $Y\sim\mathrm{Exp}(1)$。求 $P(Y\le1)$。

独立核算与答案：全概率公式给出
$P(Y\le1)=0.6\cdot\frac12+0.4\cdot(1-e^{-1})
=\frac{7}{10}-\frac{4}{10}e^{-1}$。
-/

/-- 填空题 2-5：混合分布下 $P(Y\le1)=7/10-4/10\,e^{-1}$。 -/
abbrev p2_5_stmt : Prop :=
  IsProbabilityMeasure uniform02_25 ∧
  IsProbabilityMeasure exp1_25 ∧
  IsProbabilityMeasure mixture25 ∧
  mixture25.real (Set.Iic (1 : ℝ)) =
    7 / 10 - 4 / 10 * Real.exp (-1)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_5
