module

public import awesome_exams.ma212.final.y2022_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-2

题面：设 $(X,Y)\sim N(\mu,\mu,\sigma^2,\sigma^2,0)$，则
$P\{X<Y\}=$ $\underline{\quad\quad\quad}$。

独立核算：相关系数为 $0$ 的二维正态分布中 $X$ 与 $Y$ 独立，
且 $X,Y$ 均服从 $N(\mu,\sigma^2)$（$\sigma^2>0$）。于是
$X-Y$ 服从均值为 $0$、方差为 $2\sigma^2$ 的正态分布，关于 $0$ 对称且连续，
故 $P\{X<Y\}=P\{X-Y<0\}=\frac12$。

答案：$\dfrac12$。
-/

/-- 第 2-2 题：若 $(X,Y)$ 服从上述相关系数为 $0$ 的二维正态分布
（$\sigma^2>0$），则 $P\{X<Y\}=1/2$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℝ) (v : ℝ≥0) (X Y : Ω → ℝ),
    0 < (v : ℝ) →
    HasLaw (fun ω => (X ω, Y ω)) (jointLaw22 μ v) P →
    prob P {ω | X ω < Y ω} = 1 / 2

end

end awesome_exams.ma212.final.y2022_spring.p2_2
