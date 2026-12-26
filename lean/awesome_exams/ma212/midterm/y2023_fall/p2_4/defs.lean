module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_4

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-4 的给定对象

原题面：设 $X$ 是参数为 $\lambda=\ln 2$ 的泊松随机变量，
$F(x)$ 为其分布函数，则 $F(1)=\underline{\quad\quad\quad}$。

独立核算与答案：因 $\ln2>0$，$e^{-\ln2}=\frac12$，于是
$$F(1)=P(X\le1)=P(X=0)+P(X=1)
=e^{-\ln2}(1+\ln2)=\frac{1+\ln2}{2}.$$

建模说明：`poissonLog2_24` 为 $\mathbb N$ 上参数
`Real.toNNReal (Real.log 2)` 的泊松测度；`poissonRealLog2_24` 将其经
自然嵌入映入 $\mathbb R$，其分布函数在 $1$ 处的值即命题所述。
-/

/-- 参数为 $\ln 2$ 的泊松分布测度（定义在 $\mathbb N$ 上）。 -/
noncomputable def poissonLog2_24 : Measure ℕ :=
  ProbabilityTheory.poissonMeasure (Real.toNNReal (Real.log 2))

/-- 将上述泊松分布经 $n\mapsto(n:\mathbb R)$ 推前到 $\mathbb R$。 -/
noncomputable def poissonRealLog2_24 : Measure ℝ :=
  poissonLog2_24.map (Nat.cast : ℕ → ℝ)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_4
