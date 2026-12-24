module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-1 的给定对象与概念

题面：设 $A,B,C$ 三个事件两两独立，则 $A,B,C$ 相互独立的充分必要条件是

- (A) $A$ 与 $BC$ 独立；
- (B) $AB$ 与 $A\cup C$ 独立；
- (C) $AB$ 与 $AC$ 独立；
- (D) $A\cup B$ 与 $A\cup C$ 独立。

在概率空间 $(\Omega,\mu)$ 上把事件视为集合，按标准定义：
$A$ 与 $B$ 独立指 $\mu(A\cap B)=\mu(A)\mu(B)$；两两独立指三对事件分别独立；
相互独立在两两独立之外还要求 $\mu(A\cap B\cap C)=\mu(A)\mu(B)\mu(C)$。
-/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 事件 $A$ 与 $B$ 独立：$\mu(A\cap B)=\mu(A)\mu(B)$。 -/
def indepEvents (μ : Measure Ω) (A B : Set Ω) : Prop :=
  μ (A ∩ B) = μ A * μ B

/-- 事件 $A,B,C$ 两两独立。 -/
def pairwiseIndep (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  indepEvents μ A B ∧ indepEvents μ A C ∧ indepEvents μ B C

/-- 事件 $A,B,C$ 相互独立（含两两独立与三事件乘积公式）。 -/
def mutualIndep (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  pairwiseIndep μ A B C ∧ μ (A ∩ B ∩ C) = μ A * μ B * μ C

/-- 选项 (A)：$A$ 与 $BC$（即 $B\cap C$）独立。 -/
def optionA (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  indepEvents μ A (B ∩ C)

/-- 选项 (B)：$AB$（即 $A\cap B$）与 $A\cup C$ 独立。 -/
def optionB (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  indepEvents μ (A ∩ B) (A ∪ C)

/-- 选项 (C)：$AB$ 与 $AC$ 独立。 -/
def optionC (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  indepEvents μ (A ∩ B) (A ∩ C)

/-- 选项 (D)：$A\cup B$ 与 $A\cup C$ 独立。 -/
def optionD (μ : Measure Ω) (A B C : Set Ω) : Prop :=
  indepEvents μ (A ∪ B) (A ∪ C)

end

end awesome_exams.ma212.final.y2022_spring.p1_1
