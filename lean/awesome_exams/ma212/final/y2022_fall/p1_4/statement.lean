module

public import awesome_exams.ma212.final.y2022_fall.p1_4.defs
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-4

原题面：设随机变量 $X,Y$ 均服从标准正态分布，则以下哪个是正确的？
- (A) $X+Y\sim N(0,2)$
- (B) $X^2+Y^2\sim\chi^2(2)$
- (C) $\dfrac{X^2}{Y^2}\sim F(1,1)$
- (D) $X^2$ 和 $Y^2$ 均服从 $\chi^2(1)$ 分布

独立分析与答案：注意题面并未假设 $X$ 与 $Y$ 独立，所以 (A)(B)(C) 一般不成立。
但每个标准正态随机变量的平方都服从 $\chi^2(1)$，无需独立性，故正确选项为 **(D)**。

形式化约定：命题对任意概率空间上两个（不必独立的）实值随机变量 $X,Y$，
只要它们各自的分布是 `gaussianReal 0 1`，断言 $X^2$ 与 $Y^2$ 的分布均为
`chiSquare 1`。
-/

/-- 选择题 1-4（正确选项 D）：若 $X,Y$ 均服从标准正态分布（不要求独立），
则 $X^2$ 与 $Y^2$ 均服从 $\chi^2(1)$ 分布。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    Measurable X → Measurable Y →
    μ.map X = ProbabilityTheory.gaussianReal 0 1 →
    μ.map Y = ProbabilityTheory.gaussianReal 0 1 →
    μ.map (fun ω => (X ω) ^ 2) = chiSquare 1 ∧
      μ.map (fun ω => (Y ω) ^ 2) = chiSquare 1

end

end awesome_exams.ma212.final.y2022_fall.p1_4
