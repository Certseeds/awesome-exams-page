module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-3 的给定概念

题面：随机变量 $X$ 和 $Y$ 的方差相等且不为零，则 $X$ 和 $Y$ 的相关系数为
$\rho_{XY}=1$ 的充分必要条件是( )
- (A) $\operatorname{Cov}(X+Y,X)=0$；
- (B) $\operatorname{Cov}(X+Y,Y)=0$；
- (C) $\operatorname{Cov}(X+Y,X-Y)=0$；
- (D) $\operatorname{Cov}(X-Y,X)=0$。

按标准定义，相关系数为
$\rho_{XY}=\dfrac{\operatorname{Cov}(X,Y)}{\sqrt{\operatorname{Var}(X)\operatorname{Var}(Y)}}$；
方差与协方差使用 Mathlib 的 `ProbabilityTheory.variance`、`covariance`。
-/

/-- 随机变量 $X,Y$ 在概率测度 $P$ 下的 Pearson 相关系数
$\rho_{XY}=\dfrac{\operatorname{Cov}(X,Y)}{\sqrt{\operatorname{Var}(X)\operatorname{Var}(Y)}}$。 -/
noncomputable def corrCoeff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  covariance X Y P / Real.sqrt (variance X P * variance Y P)

end

end awesome_exams.ma212.final.y2022_spring.p1_3
