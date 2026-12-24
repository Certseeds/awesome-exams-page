module

public import Mathlib.MeasureTheory.Measure.Count

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_1

open MeasureTheory
open scoped ENNReal

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-1 题的给定对象与概念

题面：同时掷两个不同颜色的骰子，观察其朝上的点数，记事件
$A=$“两个骰子的点数和等于 3”，$B=$“两个骰子的点数和等于 7”，
$C=$“至少有一个骰子的点数为 1”，求：
(1) $P(A\mid C)$；(2) $P(B\mid C)$；
(3) $A$ 和 $C$ 是否独立？说明理由。

样本空间取有序结果对 $(i,j)\in\{1,\dots,6\}^2$，用 `Fin 6 × Fin 6` 表示
（下标加一得到实际点数），配以 36 个等可能结果的均匀计数概率测度。
-/

/-- 两个不同颜色骰子的有序结果 $(i,j)$，其中 `i.val+1`、`j.val+1` 为点数。 -/
abbrev Outcome31 := Fin 6 × Fin 6

/-- 骰子点数 `i.val + 1`。 -/
def face31 (i : Fin 6) : ℕ := i.val + 1

/-- 两个骰子的点数和。 -/
def dieSum31 (p : Outcome31) : ℕ := face31 p.1 + face31 p.2

/-- 事件 $A$：点数和等于 $3$。 -/
def eventA31 : Set Outcome31 := {p | dieSum31 p = 3}

/-- 事件 $B$：点数和等于 $7$。 -/
def eventB31 : Set Outcome31 := {p | dieSum31 p = 7}

/-- 事件 $C$：至少有一个骰子的点数为 $1$。 -/
def eventC31 : Set Outcome31 :=
  {p | face31 p.1 = 1 ∨ face31 p.2 = 1}

/-- 36 个有序结果上的均匀概率测度。 -/
noncomputable def dieMeasure31 : Measure Outcome31 :=
  (36 : ℝ≥0∞)⁻¹ • Measure.count

/-- 事件概率 $P(E)=\mu(E)$。 -/
noncomputable def prob31 (μ : Measure Outcome31) (E : Set Outcome31) : ℝ :=
  μ.real E

/-- 条件概率 $P(E\mid F)=\dfrac{P(E\cap F)}{P(F)}$。 -/
noncomputable def condProb31 (μ : Measure Outcome31)
    (E F : Set Outcome31) : ℝ :=
  μ.real (E ∩ F) / μ.real F

/-- 事件 $E$ 与 $F$ 独立：$P(E\cap F)=P(E)P(F)$。 -/
def indepEvents31 (μ : Measure Outcome31)
    (E F : Set Outcome31) : Prop :=
  μ.real (E ∩ F) = μ.real E * μ.real F

end

end awesome_exams.ma212.final.y2022_spring.p3_1
