module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
(A)(B)(C) 均需要独立性才成立（反例：取 $Y=X\sim N(0,1)$，则
$X+Y=2X\sim N(0,4)\neq N(0,2)$、$X^2+Y^2=2X^2\not\sim\chi^2(2)$、
$X^2/Y^2=1\ \text{a.s.}\not\sim F(1,1)$）；而若 $X\sim N(0,1)$，则 $X^2$ 的分布
不依赖独立性，恒为自由度 $1$ 的卡方分布，故 (D) 正确。

形式化约定：$\chi^2(\nu)$ 分布用 Mathlib 的 Gamma 测度
`ProbabilityTheory.gammaMeasure (ν/2) (1/2)` 严格定义；
$F(d_1,d_2)$ 分布用显式密度 `fisherFPDF` 对 Lebesgue 测度取 `withDensity` 定义。
-/

/-- 自由度为 `df` 的卡方分布 $\chi^2(\mathrm{df})$，即形状 `df/2`、
速率 `1/2` 的 Gamma 分布。 -/
noncomputable def chiSquare (df : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((df : ℝ) / 2) (1 / 2)

/-- 自由度为 `(d1, d2)` 的 $F$ 分布密度函数。 -/
noncomputable def fisherFPDF (d1 d2 : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma (((d1 : ℝ) + (d2 : ℝ)) / 2) /
        (Real.Gamma ((d1 : ℝ) / 2) * Real.Gamma ((d2 : ℝ) / 2)) *
      Real.rpow ((d1 : ℝ) / (d2 : ℝ)) ((d1 : ℝ) / 2) *
      Real.rpow x ((d1 : ℝ) / 2 - 1) *
      Real.rpow (1 + ((d1 : ℝ) / (d2 : ℝ)) * x)
        (-((d1 : ℝ) + (d2 : ℝ)) / 2)
  else 0

/-- 自由度为 `(d1, d2)` 的 $F$ 分布测度。 -/
noncomputable def fisherF (d1 d2 : ℕ) : Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (fisherFPDF d1 d2 x))

end

end awesome_exams.ma212.final.y2022_fall.p1_4
