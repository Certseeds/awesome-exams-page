module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-1 的给定概念

题面：设 $A,B$ 是两事件，$P(A)=P(\overline B)$，$P(A\mid B)=0.2$，
$P(B\mid A)=0.3$，则 $P(A)=$ $\underline{\quad\quad\quad}$。

按标准定义，$P(A)$ 用概率测度 `μ.real A` 表示，条件概率
$P(A\mid B)=\frac{P(A\cap B)}{P(B)}$。
-/

/-- 事件 $A$ 的概率 $P(A)=\mu(A)$。 -/
noncomputable def prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) : ℝ :=
  μ.real A

/-- 条件概率 $P(A\mid B)=\dfrac{P(A\cap B)}{P(B)}$。 -/
noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : ℝ :=
  μ.real (A ∩ B) / μ.real B

end

end awesome_exams.ma212.final.y2022_spring.p2_1
