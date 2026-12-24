module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-2 的给定对象

题面：设 $(X,Y)\sim N(\mu,\mu,\sigma^2,\sigma^2,0)$，则
$P\{X<Y\}=$ $\underline{\quad\quad\quad}$。

这里 $N(\mu,\mu,\sigma^2,\sigma^2,0)$ 表示均值均为 $\mu$、方差均为
$\sigma^2$、相关系数为 $0$ 的二维正态分布。二维正态在相关系数为 $0$ 时
等于两个一元正态分布的乘积测度，故用
`(gaussianReal μ v).prod (gaussianReal μ v)`（$v=\sigma^2$）严格定义其联合分布。
-/

/-- 均值均为 $\mu$、方差均为 $v$、相关系数为 $0$ 的二维正态联合分布测度。 -/
noncomputable def jointLaw22 (μ : ℝ) (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal μ v).prod (gaussianReal μ v)

/-- 事件概率 $P(A)=\mu(A)$。 -/
noncomputable def prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) : ℝ :=
  P.real A

end

end awesome_exams.ma212.final.y2022_spring.p2_2
