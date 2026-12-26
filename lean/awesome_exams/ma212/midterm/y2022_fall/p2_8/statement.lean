module

public import awesome_exams.ma212.midterm.y2022_fall.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-8

原题面：$(X,Y)$ 的联合密度为
$f(x,y)=A e^{-(x+y)}$（$x>0,y>0$），其它为 $0$，
求 $P\{X<Y\}$。

独立核算与答案：归一化给出 $A=1$；此时联合密度为两个独立
$\mathrm{EXP}(1)$ 密度之积，且关于对角线 $x=y$ 对称，故
$P(X<Y)=1/2$。
-/

/-- 填空题 2-8：联合密度归一化当且仅当 $A=1$，
且由对称性 $P(X<Y)=1/2$。 -/
abbrev p2_8_stmt : Prop :=
  (∀ A : ℝ, IsProbabilityMeasure (jointMeasure28 A) ↔ A = 1) ∧
  IsProbabilityMeasure expPair28 ∧
  jointMeasure28 1 = expPair28 ∧
  expPair28.real {p : ℝ × ℝ | p.1 < p.2} = 1 / 2

end

end awesome_exams.ma212.midterm.y2022_fall.p2_8
