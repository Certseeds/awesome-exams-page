module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-1 的给定对象

题面：某班 $90\%$ 学生考试及格，$10\%$ 不及格；及格学生中 $90\%$ 按时交作业，
不及格学生中 $10\%$ 按时交作业。随机抽取一位学生，求：
(1) 该学生按时交作业的概率；
(2) 已知其按时交作业，求他考试及格的概率。

`condProb31 P A B` 表示条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。
-/

/-- 条件概率 $P(A\mid B)$。 -/
noncomputable def condProb31 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

end

end awesome_exams.ma212.final.y2023_spring.p3_1
