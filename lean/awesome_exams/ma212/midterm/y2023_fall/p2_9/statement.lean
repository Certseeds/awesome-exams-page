module

public import awesome_exams.ma212.midterm.y2023_fall.p2_9.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-9

原题面：两个相互独立的随机变量 $X,Y$ 均取值于 $\{0,1\}$，且
$P(X=0,Y=1)=\frac14$、$P(X=1,Y=0)=\frac16$，则
$P(X=0,Y=0)=\underline{\quad\quad\quad}$。

独立核算与答案（含回忆版疑点）：令 $p=P(X=0)$、$q=P(Y=1)$，
则 $pq=1/4$、$(1-p)(1-q)=1/6$，解得
$\{p,q\}=\{3/4,1/3\}$，故
$P(X=0,Y=0)=p(1-q)\in\{1/2,1/12\}$。
两值均可实现（下方用乘积测度分别验证），因此题面条件下答案不唯一；
若需唯一答案须补充额外条件。
-/

/-- 填空题 2-9：在题设独立性及两个已知格概率下，
$P(X=0,Y=0)$ 只能是 $1/2$ 或 $1/12$；并且这两个值均可由独立乘积分布实现。 -/
abbrev p2_9_stmt : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    binaryIndep29 P A B →
    P.real (A ∩ Bᶜ) = 1 / 4 →
    P.real (Aᶜ ∩ B) = 1 / 6 →
    P.real (A ∩ B) = 1 / 2 ∨ P.real (A ∩ B) = 1 / 12) ∧
  IsProbabilityMeasure (independentModel29 (3 / 4) (2 / 3)) ∧
  (independentModel29 (3 / 4) (2 / 3)).real (cell29 0 1) = 1 / 4 ∧
  (independentModel29 (3 / 4) (2 / 3)).real (cell29 1 0) = 1 / 6 ∧
  (independentModel29 (3 / 4) (2 / 3)).real (cell29 0 0) = 1 / 2 ∧
  IsProbabilityMeasure (independentModel29 (1 / 3) (1 / 4)) ∧
  (independentModel29 (1 / 3) (1 / 4)).real (cell29 0 1) = 1 / 4 ∧
  (independentModel29 (1 / 3) (1 / 4)).real (cell29 1 0) = 1 / 6 ∧
  (independentModel29 (1 / 3) (1 / 4)).real (cell29 0 0) = 1 / 12

end

end awesome_exams.ma212.midterm.y2023_fall.p2_9
