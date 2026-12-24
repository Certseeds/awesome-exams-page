module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-4 的给定对象

原题面：设随机变量 $X$ 和 $Y$ 的相关系数为 $0.9$，若 $z=X-0.4$，则 $Y$ 和
$z$ 的相关系数为 ______。

独立核算：平移不改变协方差与方差，
$\operatorname{Cov}(Y,X-c)=\operatorname{Cov}(Y,X)$，
$\operatorname{Var}(X-c)=\operatorname{Var}(X)$，故
$\rho(Y,X-c)=\rho(X,Y)=0.9$。
-/

/-- 实值随机变量 $X,Y$ 的相关系数
$\rho(X,Y)=\dfrac{\operatorname{Cov}(X,Y)}{\sqrt{\operatorname{Var}(X)\operatorname{Var}(Y)}}$。 -/
noncomputable def corrCoeff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ProbabilityTheory.covariance X Y μ /
    Real.sqrt (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ)

end

end awesome_exams.ma212.final.y2021_fall.p2_4
