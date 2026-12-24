module

public import awesome_exams.ma212.final.y2020_spring.p2_8.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_8

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 填空题 2-8

原题面：已知 $E(X)=0$、$D(X)=4$，则 $E[(3X-2)^2]=$ $\underline{\quad\quad\quad}$。

独立核算：
由 $D(X)=E(X^2)-[E(X)]^2$ 及 $E(X)=0$ 得 $E(X^2)=D(X)=4$。
展开平方并利用期望的线性性：
$$
E[(3X-2)^2]
=E(9X^2-12X+4)
=9E(X^2)-12E(X)+4
=9\cdot4-12\cdot0+4=40.
$$

答案：$40$。
-/

/-- 第 2-8 题：若 $E(X)=0$、$D(X)=4$，则 $E[(3X-2)^2]=40$。 -/
abbrev p2_8_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ), MemLp X 2 μ →
    (∫ ω, X ω ∂μ) = 0 →
    variance X μ = 4 →
    (∫ ω, squareAffine28 X ω ∂μ) = 40

end

end awesome_exams.ma212.final.y2020_spring.p2_8
