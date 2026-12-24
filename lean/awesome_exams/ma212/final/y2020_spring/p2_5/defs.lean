module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_5

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- $X,Y$ 独立且都服从参数为 $3$ 的泊松分布的联合分布：
两个独立 `poissonMeasure 3` 的乘积测度（定义在 $\mathbb N\times\mathbb N$ 上）。 -/
noncomputable def poissonPair25 : Measure (ℕ × ℕ) :=
  (poissonMeasure (3 : ℝ≥0)).prod (poissonMeasure (3 : ℝ≥0))

/-- 随机变量 $X$（取第一坐标并嵌入 $\mathbb R$）。 -/
def X25 (p : ℕ × ℕ) : ℝ := (p.1 : ℝ)

/-- 随机变量 $Y$（取第二坐标并嵌入 $\mathbb R$）。 -/
def Y25 (p : ℕ × ℕ) : ℝ := (p.2 : ℝ)

end

end awesome_exams.ma212.final.y2020_spring.p2_5
