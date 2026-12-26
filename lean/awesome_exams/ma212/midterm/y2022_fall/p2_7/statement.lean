module

public import awesome_exams.ma212.midterm.y2022_fall.p2_7.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_7

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-7

原题面：离散型随机变量 $X,Y$ 独立，
$P\{X=k\}=P\{Y=k\}=\frac{k+1}{3}$（$k=0,1$），
求 $P\{X=Y\}$。

独立核算与答案：由独立性
$P(X=Y)=\left(\frac13\right)^2+\left(\frac23\right)^2=5/9$。
-/

/-- 填空题 2-7：独立离散变量满足 $P(X=Y)=5/9$，
且联合测度具有给定的乘积型边缘分布。 -/
abbrev p2_7_stmt : Prop :=
  IsProbabilityMeasure joint27 ∧
  (∀ k : Fin 2, joint27.real {p : Fin 2 × Fin 2 | p.1 = k} = pX27 k) ∧
  (∀ k : Fin 2, joint27.real {p : Fin 2 × Fin 2 | p.2 = k} = pY27 k) ∧
  joint27.real {p : Fin 2 × Fin 2 | p.1 = p.2} = 5 / 9

end

end awesome_exams.ma212.midterm.y2022_fall.p2_7
