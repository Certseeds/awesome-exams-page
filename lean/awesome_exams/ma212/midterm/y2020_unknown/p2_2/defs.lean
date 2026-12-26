module

public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-2 的给定对象

题面：设 $A,B,C$ 两两独立且三个事件不能同时发生，若每个事件发生的概率相同，
则 $P(A\cup B\cup C)$ 的最大值为 $\underline{\quad\quad\quad}$。

答案：$3/4$。设 $P(A)=P(B)=P(C)=p$。两两独立给出
$P(AB)=P(AC)=P(BC)=p^2$，又 $P(ABC)=0$，故
$$P(A\cup B\cup C)=3p-3p^2=3p(1-p)\le\frac34,$$
等号在 $p=1/2$ 时取到。下面用 $\Omega=\mathrm{Fin}\,4$ 上的均匀测度与
事件 $A=\{0,1\},B=\{0,2\},C=\{1,2\}$ 验证可达：此时
$P(A)=P(B)=P(C)=1/2$，$P(AB)=P(AC)=P(BC)=1/4$，$P(ABC)=0$，
且 $P(A\cup B\cup C)=3/4$。
-/

/-- $\mathrm{Fin}\,4$ 上的均匀概率测度。 -/
noncomputable def unifFin4_22 : Measure (Fin 4) :=
  Measure.uniformOfFinset Finset.univ

/-- 事件 $A=\{0,1\}$。 -/
def eventA22 : Set (Fin 4) := {i : Fin 4 | i = 0 ∨ i = 1}

/-- 事件 $B=\{0,2\}$。 -/
def eventB22 : Set (Fin 4) := {i : Fin 4 | i = 0 ∨ i = 2}

/-- 事件 $C=\{1,2\}$。 -/
def eventC22 : Set (Fin 4) := {i : Fin 4 | i = 1 ∨ i = 2}

/-- 三个事件两两独立、概率均为 $p$、三重交为空的事件组假设。 -/
def PairwiseIndepTriple22 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C : Set Ω) (p : ℝ) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
    P.real A = p ∧ P.real B = p ∧ P.real C = p ∧
    P.real (A ∩ B) = p * p ∧ P.real (A ∩ C) = p * p ∧
    P.real (B ∩ C) = p * p ∧
    P.real (A ∩ B ∩ C) = 0

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_2
