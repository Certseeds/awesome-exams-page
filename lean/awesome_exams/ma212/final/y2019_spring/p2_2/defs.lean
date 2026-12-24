module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_2

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-2 的给定对象

原题面：设样本 $X_1,X_2,\cdots,X_n$ 为来自总体 $X\sim N(0,1^2)$
的独立样本，则 $\sum_{i=1}^n X_i^2$ 服从
$\underline{\quad\quad\quad}$ 分布，其期望为
$\underline{\quad\quad\quad}$。

建模约定：
- `sampleLaw02 n` 是独立样本向量 $(X_1,\dots,X_n)\sim N(0,1)$ 的
  联合分布（`Measure.pi` 取 $n$ 个 `gaussianReal 0 1`）；
- `sumSquares n ω = ∑ i, (ω i)^2` 表示平方和 $\sum X_i^2$；
- 自由度为 `n` 的 $\chi^2(n)$ 分布用 `chiSquareMeasure n` 严格定义为
  Gamma 分布 `gammaMeasure (n/2) (1/2)`（形状 $n/2$、速率 $1/2$，
  对 $n=1$ 退化为 $\chi^2(1)$）；当 $n\ge1$ 时它确为概率测度。
-/

/-- 来自 $N(0,1)$ 的容量为 `n` 的独立样本向量的联合分布。 -/
noncomputable def sampleLaw02 (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0))

/-- 平方和 $\sum_{i=1}^n X_i^2$。 -/
noncomputable def sumSquares (n : ℕ) (ω : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ω i) ^ 2

/-- 自由度为 `n` 的 $\chi^2$ 分布测度：`gammaMeasure (n/2) (1/2)`。 -/
noncomputable def chiSquareMeasure (n : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2)

end

end awesome_exams.ma212.final.y2019_spring.p2_2
