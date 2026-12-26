module

public import awesome_exams.ma212.midterm.y2023_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-4

原题面：设 $X$ 是参数为 $\lambda=\ln 2$ 的泊松随机变量，
$F(x)$ 为其分布函数，则 $F(1)=\underline{\quad\quad\quad}$。

独立核算与答案：$F(1)=P(X\le1)=e^{-\ln2}(1+\ln2)
=\frac{1+\ln2}{2}$。
-/

/-- 填空题 2-4：参数为 $\ln2$ 的泊松分布满足
$F(1)=(1+\ln2)/2$。 -/
abbrev p2_4_stmt : Prop :=
  IsProbabilityMeasure poissonLog2_24 ∧
  poissonRealLog2_24.real (Set.Iic (1 : ℝ)) = (1 + Real.log 2) / 2

end

end awesome_exams.ma212.midterm.y2023_fall.p2_4
