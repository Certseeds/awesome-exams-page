module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_8

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-8 的给定对象

题面：设 $X_1,\dots,X_n$ 为来自标准正态总体 $N(0,1)$ 的一个样本，问 $C$ 为何值时，
统计量
$$\frac{C(X_1+X_2+X_3+X_4)}{\sqrt{X_5^2+X_6^2}}$$
服从自由度为 $2$ 的 $t$ 分布。

Mathlib 没有现成的 $t$ 分布，这里按标准定义给出：
`chiSquare2Measure28` 是自由度为 $2$ 的 $\chi^2$ 分布
（取 Mathlib 的 Gamma 测度：形状 $1$、速率 $1/2$，密度
$\tfrac12e^{-x/2}\mathbf 1_{x\ge0}$）；`studentT2Measure28` 定义为独立
$Z\sim N(0,1)$ 与 $V\sim\chi^2(2)$ 的比值 $Z/\sqrt{V/2}$ 的分布。
`studentStat28` 为题目中的统计量（参数为 $C$）。
-/

/-- 自由度 $2$ 的 $\chi^2$ 分布，即形状 $1$、速率 $1/2$ 的 Gamma 分布。 -/
noncomputable def chiSquare2Measure28 : Measure ℝ :=
  gammaMeasure 1 (1 / 2 : ℝ)

/-- 自由度 $2$ 的 $t$ 分布：独立 $Z\sim N(0,1)$ 与 $V\sim\chi^2(2)$ 之比
$Z/\sqrt{V/2}$ 的分布。 -/
noncomputable def studentT2Measure28 : Measure ℝ :=
  ((gaussianReal 0 1).prod chiSquare2Measure28).map
    (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / 2))

/-- 题目中的统计量 $C(X_1+\cdots+X_4)/\sqrt{X_5^2+X_6^2}$。 -/
noncomputable def studentStat28 {Ω : Type*} (c : ℝ)
    (X : Fin 6 → Ω → ℝ) (ω : Ω) : ℝ :=
  c * (X 0 ω + X 1 ω + X 2 ω + X 3 ω) /
    Real.sqrt ((X 4 ω) ^ 2 + (X 5 ω) ^ 2)

end

end awesome_exams.ma212.final.y2023_spring.p2_8
