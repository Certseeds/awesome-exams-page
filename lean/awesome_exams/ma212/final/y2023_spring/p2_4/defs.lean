module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-4 的给定对象

题面：随机变量 $X,Y$ 满足 $D(X)=D(Y)=D(X+Y)\ne0$，求相关系数 $\rho_{XY}$。

`corr24 P X Y` 为概率空间 $(\Omega,P)$ 上随机变量的相关系数
$\operatorname{Cov}(X,Y)/(\sqrt{\operatorname{Var}X}\sqrt{\operatorname{Var}Y})$。
-/

/-- 随机变量 $X,Y$ 在概率测度 $P$ 下的相关系数。 -/
noncomputable def corr24 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  covariance X Y P /
    (Real.sqrt (variance X P) * Real.sqrt (variance Y P))

end

end awesome_exams.ma212.final.y2023_spring.p2_4
