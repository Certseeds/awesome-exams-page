module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-5 的给定对象

题面：正态总体标准差为 $5$，均值未知。原假设 $H_0:\mu\le 80$，备择假设
$H_1:\mu>80$。抽取 $4$ 个数据检验，当样本均值不小于 $84.9$ 时拒绝 $H_0$，
求显著性水平 $\alpha$。

`sampleMean15 X` 为 $4$ 个独立观测的样本均值；`rejectProb15 P X` 为在该模型下
拒绝 $H_0$ 的概率。
-/

/-- $4$ 个观测 $X_0,\dots,X_3$ 的样本均值。 -/
noncomputable def sampleMean15 {Ω : Type*} (X : Fin 4 → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 4 : ℝ) * (∑ i : Fin 4, X i ω)

/-- 拒绝域 $\{\bar X\ge 84.9\}$ 的概率。 -/
noncomputable def rejectProb15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin 4 → Ω → ℝ) : ℝ :=
  P.real {ω : Ω | (849 / 10 : ℝ) ≤ sampleMean15 X ω}

end

end awesome_exams.ma212.final.y2023_spring.p1_5
