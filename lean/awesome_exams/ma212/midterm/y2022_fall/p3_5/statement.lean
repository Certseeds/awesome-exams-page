module

public import awesome_exams.ma212.midterm.y2022_fall.p3_5.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-5

原题面：$X,Y$ 独立，$X\in\{0,1,2\}$、$Y\in\{0,1\}$，
$P\{X=0\}=1/6$，$P\{X=0,Y=1\}=P\{X=1,Y=0\}=1/8$。
(1) 求联合分布律；(2) 求 $X+Y$ 的分布律。

独立核算与答案：由独立性得边缘
$(P(X=0),P(X=1),P(X=2))=(1/6,1/2,1/3)$，
$(P(Y=0),P(Y=1))=(1/4,3/4)$，联合表为
$P(0,0)=1/24,\ P(0,1)=1/8,\ P(1,0)=1/8,\ P(1,1)=3/8,\
P(2,0)=1/12,\ P(2,1)=1/4$；
和的分布为 $P(0)=1/24,\ P(1)=1/4,\ P(2)=11/24,\ P(3)=1/4$。
-/

/-- 解答题 3-5(1)：联合分布测度归一化，且所有格子
及边缘概率与联合表一致。 -/
abbrev p3_5_1_stmt : Prop :=
  IsProbabilityMeasure joint35 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 0} = 1 / 6 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 1} = 1 / 2 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 2} = 1 / 3 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.2 = 0} = 1 / 4 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.2 = 1} = 3 / 4 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 0 ∧ p.2 = 0} = 1 / 24 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 0 ∧ p.2 = 1} = 1 / 8 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 1 ∧ p.2 = 0} = 1 / 8 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 1 ∧ p.2 = 1} = 3 / 8 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 2 ∧ p.2 = 0} = 1 / 12 ∧
  joint35.real {p : Fin 3 × Fin 2 | p.1 = 2 ∧ p.2 = 1} = 1 / 4

/-- 解答题 3-5(2)：$X+Y$ 的分布律。 -/
abbrev p3_5_2_stmt : Prop :=
  IsProbabilityMeasure sumLaw35 ∧
  sumLaw35.real ({0} : Set ℕ) = 1 / 24 ∧
  sumLaw35.real ({1} : Set ℕ) = 1 / 4 ∧
  sumLaw35.real ({2} : Set ℕ) = 11 / 24 ∧
  sumLaw35.real ({3} : Set ℕ) = 1 / 4 ∧
  (∀ k : ℕ, 4 ≤ k → sumLaw35.real ({k} : Set ℕ) = 0)

/-- 解答题 3-5 两个小问的合取。 -/
abbrev p3_5_stmt : Prop := p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.midterm.y2022_fall.p3_5
