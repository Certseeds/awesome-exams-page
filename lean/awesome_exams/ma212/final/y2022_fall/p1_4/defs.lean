module

public import Mathlib.Probability.Distributions.Gamma

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-4 的给定概念

原题面：设随机变量 $X,Y$ 均服从标准正态分布，则以下哪个是正确的？
- (A) $X+Y\sim N(0,2)$；
- (B) $X^2+Y^2\sim\chi^2(2)$；
- (C) $\dfrac{X^2}{Y^2}\sim F(1,1)$；
- (D) $X^2$ 和 $Y^2$ 均服从 $\chi^2(1)$ 分布。

分析与答案：题面只给出 $X,Y$ 各自服从标准正态分布，**未假设二者独立**。
(A)(B)(C) 均需要独立性才成立；而若 $X\sim N(0,1)$，则 $X^2$ 的分布
不依赖独立性，恒为自由度 $1$ 的卡方分布，故 (D) 正确。

形式化约定：$\chi^2(\nu)$ 分布用 Mathlib 的 Gamma 测度
`ProbabilityTheory.gammaMeasure (ν/2) (1/2)` 严格定义（其密度为
$\frac{1}{2^{\nu/2}\Gamma(\nu/2)}x^{\nu/2-1}e^{-x/2},\ x>0$）。
-/

/-- 自由度为 `df` 的卡方分布 $\chi^2(\mathrm{df})$，即形状 `df/2`、
速率 `1/2` 的 Gamma 分布。 -/
noncomputable def chiSquare (df : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((df : ℝ) / 2) (1 / 2)

end

end awesome_exams.ma212.final.y2022_fall.p1_4
