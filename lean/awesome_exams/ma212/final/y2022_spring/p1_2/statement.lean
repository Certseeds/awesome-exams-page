module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import awesome_exams.ma212.final.y2022_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-2

题面：设 $X\sim N(2,1)$，$Y\sim N(-1,1)$，且 $X,Y$ 独立，
记 $Z=3X-2Y-6$，则 $Z\sim(\quad)$。
- (A) $N(2,1)$；
- (B) $N(2,13)$；
- (C) $N(1,1)$；
- (D) $N(1,5)$。

独立核算：
$3X\sim N(6,9)$，$-2Y\sim N(2,4)$，且二者独立，故
$3X-2Y\sim N(6+2,9+4)=N(8,13)$。
再减去常数 $6$，得
$Z=3X-2Y-6\sim N(8-6,13)=N(2,13)$。
因此正确选项为 (B)。
-/

/-- 1-2 题：若 $X\sim N(2,1)$、$Y\sim N(-1,1)$ 且独立，
则 $Z=3X-2Y-6\sim N(2,13)$（选项 B）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    HasLaw X (gaussianReal 2 (1 : ℝ≥0)) P →
    HasLaw Y (gaussianReal (-1) (1 : ℝ≥0)) P →
    IndepFun X Y P →
    HasLaw (linearComb12 X Y) (gaussianReal 2 (13 : ℝ≥0)) P

end

end awesome_exams.ma212.final.y2022_spring.p1_2
