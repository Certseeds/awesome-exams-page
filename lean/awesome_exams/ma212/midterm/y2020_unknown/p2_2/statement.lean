module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_2.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-2

原题面：设 $A,B,C$ 两两独立且三个事件不能同时发生，
若每个事件发生的概率相同，则 $P(A\cup B\cup C)$ 的最大值为
$\underline{\quad\quad\quad}$。

答案：$3/4$。设公共概率为 $p$，则两两独立给出三个两两交的概率都是 $p^2$，
由容斥原理与 $P(ABC)=0$：
$$P(A\cup B\cup C)=3p-3p^2=3p(1-p)\le\frac34,$$
当 $p=1/2$ 时取等号。下面在 $\Omega=\mathrm{Fin}\,4$ 的均匀测度上取
$A=\{0,1\},B=\{0,2\},C=\{1,2\}$，可验证两两独立、$P(ABC)=0$、
$P(A)=P(B)=P(C)=1/2$ 且 $P(A\cup B\cup C)=3/4$，故最大值可达。
-/

/-- 填空题 2-2：两两独立、等概率且三重交为空的事件，
其并的概率不超过 $3/4$，且 $3/4$ 可达到。 -/
abbrev p2_2_stmt : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B C : Set Ω) (p : ℝ),
    PairwiseIndepTriple22 P A B C p → P.real (A ∪ B ∪ C) ≤ 3 / 4) ∧
  IsProbabilityMeasure unifFin4_22 ∧
  PairwiseIndepTriple22 unifFin4_22 eventA22 eventB22 eventC22 (1 / 2) ∧
  unifFin4_22.real (eventA22 ∪ eventB22 ∪ eventC22) = 3 / 4

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_2
