module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-5 题的给定对象

题面：设总体 $X$ 的频率函数为

| $x$ | 1 | 2 | 3 |
| :---: | :---: | :---: | :---: |
| $p_k$ | $\theta^2$ | $2\theta(1-\theta)$ | $(1-\theta)^2$ |

其中 $\theta(0<\theta<1)$ 为未知参数。已知取得了样本值
$x_1=1,\ x_2=2,\ x_3=1$。
(1) 求 $\theta$ 的最大似然估计值；
(2) 求 $\theta$ 的矩估计值。

这里 `pmf35 θ` 为上述频率函数，`law35 θ` 为其对应的概率测度
$\theta^2\delta_1+2\theta(1-\theta)\delta_2+(1-\theta)^2\delta_3$，
`likelihood35 θ` 为样本 $(1,2,1)$ 的似然函数
$p_\theta(1)\,p_\theta(2)\,p_\theta(1)$。
-/

/-- 总体 $X$ 的频率函数：$P(X=1)=\theta^2$，
$P(X=2)=2\theta(1-\theta)$，$P(X=3)=(1-\theta)^2$。 -/
noncomputable def pmf35 (θ x : ℝ) : ℝ :=
  if x = 1 then θ ^ 2
  else if x = 2 then 2 * θ * (1 - θ)
  else if x = 3 then (1 - θ) ^ 2
  else 0

/-- 第 3-5 题中总体 $X$ 对应参数 $\theta$ 的概率测度。 -/
noncomputable def law35 (θ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (pmf35 θ 1) • Measure.dirac 1 +
    ENNReal.ofReal (pmf35 θ 2) • Measure.dirac 2 +
    ENNReal.ofReal (pmf35 θ 3) • Measure.dirac 3

/-- 总体 $X$ 的均值 $E_\theta(X)$。 -/
noncomputable def mean35 (θ : ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(law35 θ)

/-- 样本 $(x_1,x_2,x_3)=(1,2,1)$ 的似然函数
$L(\theta)=p_\theta(1)p_\theta(2)p_\theta(1)$。 -/
noncomputable def likelihood35 (θ : ℝ) : ℝ :=
  pmf35 θ 1 * pmf35 θ 2 * pmf35 θ 1

end

end awesome_exams.ma212.final.y2022_spring.p3_5
