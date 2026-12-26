module

public import awesome_exams.ma212.midterm.y2023_fall.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-8

原题面：设 $X\sim U(0,1)$，给定 $X$ 时 $Y\sim U(0,X)$。
记 $A=\{Y\ge1/3\}$、$B=\{X\le2/3\}$，则
$P(B\mid A)=\underline{\quad\quad\quad}$。

独立核算与答案：联合密度为 $1/x$（$0<y<x<1$）。计算得
$P(A)=\frac{2-\ln3}{3}$、$P(A\cap B)=\frac{1-\ln2}{3}$，
故 $P(B\mid A)=\frac{1-\ln2}{2-\ln3}$。
-/

/-- 填空题 2-8：联合密度 $1/x$（$0<y<x<1$）下，
$P(X\le2/3\mid Y\ge1/3)=\dfrac{1-\ln2}{2-\ln3}$。 -/
abbrev p2_8_stmt : Prop :=
  IsProbabilityMeasure jointMeasure28 ∧
  jointMeasure28.real eventA28 ≠ 0 ∧
  condProb28 = (1 - Real.log 2) / (2 - Real.log 3)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_8
