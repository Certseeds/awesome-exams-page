module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-10 的给定对象

原题面：设 $X$ 与 $Y$ 是两个随机变量，且
$P\{X\ge0,Y\ge0\}=\frac37$，
$P\{X\ge0\}=P\{Y\ge0\}=\frac47$。求 $P\{\max\{X,Y\}\ge0\}$。

独立核算与答案：记 $A=\{X\ge0\}$、$B=\{Y\ge0\}$。则
$\{\max\{X,Y\}\ge0\}=A\cup B$。由容斥公式，
$$P(A\cup B)=P(A)+P(B)-P(A\cap B)
=\frac47+\frac47-\frac37=\frac57.$$

建模约定：用抽象概率空间中的事件 $A,B$ 表示上述两个事件，
命题只涉及事件概率，不需要 $X,Y$ 的具体分布。
-/

/-- 并事件概率 $P(A\cup B)$。 -/
noncomputable def unionProb210 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∪ B)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_10
