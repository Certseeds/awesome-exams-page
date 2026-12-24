module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-3 的给定对象

题面：设 $X,Y$ 为联合正态随机变量，均值与方差分别为 $\mu_X,\sigma_X^2$ 与
$\mu_Y,\sigma_Y^2$，相关系数为 $\rho$，$W=aX-bY$（$a,b$ 为常数），求 $W$ 的方差。

`corr13 P X Y` 是概率空间 $(\Omega,P)$ 上随机变量 $X,Y$ 的相关系数，定义为
$\operatorname{Cov}(X,Y)/(\sqrt{\operatorname{Var}X}\sqrt{\operatorname{Var}Y})$。
命题 `p1_3_stmt` 以 `corr13 P X Y = ρ`（并配合 $\sigma_X,\sigma_Y>0$ 及
$\operatorname{Var}X=\sigma_X^2,\ \operatorname{Var}Y=\sigma_Y^2$）刻画
“$\rho$ 是相关系数”，而不是直接假设协方差的值。 -/

/-- 随机变量 $X,Y$ 在概率测度 $P$ 下的相关系数。 -/
noncomputable def corr13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  covariance X Y P /
    (Real.sqrt (variance X P) * Real.sqrt (variance Y P))

end

end awesome_exams.ma212.final.y2023_spring.p1_3
