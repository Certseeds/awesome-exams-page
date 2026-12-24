module

public import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-2 的给定对象

题面：设 $X\sim N(2,1)$，$Y\sim N(-1,1)$，且 $X,Y$ 独立，
记 $Z=3X-2Y-6$，则 $Z\sim(\quad)$。
- (A) $N(2,1)$；
- (B) $N(2,13)$；
- (C) $N(1,1)$；
- (D) $N(1,5)$。

这里 `gaussianReal μ v` 表示均值为 $\mu$、方差为 $v:\mathbb{R}_{\ge0}$ 的正态分布。
-/

/-- 题设随机变量 $Z=3X-2Y-6$。 -/
noncomputable def linearComb12 {Ω : Type*} (X Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => 3 * X ω - 2 * Y ω - 6

end

end awesome_exams.ma212.final.y2022_spring.p1_2
