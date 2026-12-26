module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-5 的给定对象

原题面：假设离散型随机变量 $X$ 的频率函数（即概率质量函数）为
$P(X=1)=0.6$、$P(X=0)=0.4$；当 $X=1$ 时 $Y\sim U(0,2)$，当 $X=0$ 时
$Y\sim\mathrm{Exp}(1)$。求 $P(Y\le1)$。

独立核算与答案：由全概率公式，
$$P(Y\le1)=P(X=1)P(Y\le1\mid X=1)+P(X=0)P(Y\le1\mid X=0).$$
对 $Y\mid X=1\sim U(0,2)$，$P(Y\le1)=1/2$；对 $Y\mid X=0\sim\mathrm{Exp}(1)$，
$P(Y\le1)=1-e^{-1}$。故
$$P(Y\le1)=\frac35\cdot\frac12+\frac25(1-e^{-1})
=\frac{7}{10}-\frac{4}{10}e^{-1}.$$

建模约定：`uniform02_25` 为 $(0,2)$ 上密度 $1/2$ 的均匀测度，
`exp1_25` 为 $\mathrm{Exp}(1)$，`mixture25` 为按 $3/5$ 与 $2/5$ 混合的
（关于 $Y$ 的）概率测度。
-/

/-- $(0,2)$ 上密度 $1/2$ 的均匀概率测度。 -/
noncomputable def uniform02_25 : Measure ℝ :=
  ENNReal.ofReal ((1 : ℝ) / 2) • volume.restrict (Set.Ioo (0 : ℝ) 2)

/-- 参数为 $1$ 的指数分布。 -/
noncomputable def exp1_25 : Measure ℝ :=
  ProbabilityTheory.expMeasure (1 : ℝ)

/-- 混合测度 $\frac35 U(0,2)+\frac25\mathrm{Exp}(1)$。 -/
noncomputable def mixture25 : Measure ℝ :=
  (ENNReal.ofReal ((3 : ℝ) / 5) • uniform02_25) +
    (ENNReal.ofReal ((2 : ℝ) / 5) • exp1_25)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_5
