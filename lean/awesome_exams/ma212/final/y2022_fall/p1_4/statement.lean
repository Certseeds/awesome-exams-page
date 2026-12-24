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

独立分析与答案：注意题面并未假设 $X$ 与 $Y$ 独立，所以 (A)(B)(C) 一般不成立
（取 $Y=X\sim N(0,1)$ 即可同时证伪三者）。
但每个标准正态随机变量的平方都服从 $\chi^2(1)$，无需独立性，故正确选项为 **(D)**。

形式化约定：分别形式化四个选项 `optionA`、`optionB`、`optionC`、`optionD`，
总命题 `p1_4_stmt` 断言选项 (D) 恒成立，且干扰项 (A)、(B)、(C) 均不成立。
-/

/-- 选项 (A)：若 $X,Y$ 均服从标准正态分布（未假设独立），则 $X+Y\sim N(0,2)$。 -/
abbrev optionA : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    Measurable X → Measurable Y →
    μ.map X = ProbabilityTheory.gaussianReal 0 1 →
    μ.map Y = ProbabilityTheory.gaussianReal 0 1 →
    μ.map (fun ω => X ω + Y ω) = ProbabilityTheory.gaussianReal 0 2

/-- 选项 (B)：若 $X,Y$ 均服从标准正态分布（未假设独立），则 $X^2+Y^2\sim\chi^2(2)$。 -/
abbrev optionB : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    Measurable X → Measurable Y →
    μ.map X = ProbabilityTheory.gaussianReal 0 1 →
    μ.map Y = ProbabilityTheory.gaussianReal 0 1 →
    μ.map (fun ω => (X ω) ^ 2 + (Y ω) ^ 2) = chiSquare 2

/-- 选项 (C)：若 $X,Y$ 均服从标准正态分布（未假设独立），则 $X^2/Y^2\sim F(1,1)$。 -/
abbrev optionC : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    Measurable X → Measurable Y →
    μ.map X = ProbabilityTheory.gaussianReal 0 1 →
    μ.map Y = ProbabilityTheory.gaussianReal 0 1 →
    μ.map (fun ω => (X ω) ^ 2 / (Y ω) ^ 2) = fisherF 1 1

/-- 选项 (D)：若 $X,Y$ 均服从标准正态分布（不要求独立），
则 $X^2$ 与 $Y^2$ 均服从 $\chi^2(1)$ 分布。 -/
abbrev optionD : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    Measurable X → Measurable Y →
    μ.map X = ProbabilityTheory.gaussianReal 0 1 →
    μ.map Y = ProbabilityTheory.gaussianReal 0 1 →
    μ.map (fun ω => (X ω) ^ 2) = chiSquare 1 ∧
      μ.map (fun ω => (Y ω) ^ 2) = chiSquare 1

/-- 选择题 1-4（正确选项 D）：选项 (D) 成立，且 (A)、(B)、(C) 均不成立。 -/
abbrev p1_4_stmt : Prop :=
  optionD ∧ ¬ optionA ∧ ¬ optionB ∧ ¬ optionC

end

end awesome_exams.ma212.final.y2022_fall.p1_4
