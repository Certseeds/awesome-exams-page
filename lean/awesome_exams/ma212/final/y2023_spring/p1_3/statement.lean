module

public import awesome_exams.ma212.final.y2023_spring.p1_3.defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-3

原题面：设 $X$ 和 $Y$ 为联合正态随机变量，其均值和方差分别为 $\mu_X$ 和
$\sigma_X^2$、$\mu_Y$ 和 $\sigma_Y^2$，且相关系数为 $\rho$。如果 $W=aX-bY$，
其中 $a,b$ 是常数，则 $W$ 的方差等于（　）。

选项：
A. $a^2\sigma_X^2-b^2\sigma_Y^2-2ab\rho\sigma_X\sigma_Y$；
B. $a^2\sigma_X^2+b^2\sigma_Y^2-2ab\rho\sigma_X\sigma_Y$；
C. $a^2\sigma_X^2+b^2\sigma_Y^2+2ab\rho\sigma_X\sigma_Y$；
D. $a^2\sigma_X^2+b^2\sigma_Y^2-2ab\rho$。

独立计算：由方差与协方差的双线性，
$$\operatorname{Var}(aX-bY)
=a^2\operatorname{Var}(X)+b^2\operatorname{Var}(Y)-2ab\operatorname{Cov}(X,Y).$$
相关系数定义（`corr13`）给出
$\rho=\operatorname{Cov}(X,Y)/(\sqrt{\operatorname{Var}X}\sqrt{\operatorname{Var}Y})$；
在 $\sigma_X>0,\sigma_Y>0$ 且 $\operatorname{Var}(X)=\sigma_X^2$、
$\operatorname{Var}(Y)=\sigma_Y^2$ 时，得
$\operatorname{Cov}(X,Y)=\rho\sigma_X\sigma_Y$，代入即得
$$\operatorname{Var}(W)=a^2\sigma_X^2+b^2\sigma_Y^2-2ab\rho\sigma_X\sigma_Y.$$
故答案为 B。该计算对任意二阶矩有限的随机变量都成立，特别覆盖联合正态情形。

形式化约定：命题假设 `0 < σX`、`0 < σY`、方差分别为 `σX^2`、`σY^2`，
并以 `corr13 P X Y = ρ` 表示 $\rho$ 为由 `corr13` 定义的实际相关系数
（而非直接假设协方差的值）；另外保留均值与联合正态、二阶矩有限条件。 -/

/-- 1-3 题：联合正态（更一般地，二阶矩有限）随机变量在 $\sigma_X,\sigma_Y>0$、
方差为 $\sigma_X^2,\sigma_Y^2$、相关系数为 $\rho$ 时，$W=aX-bY$ 的方差满足
选项 B 的公式。 -/
abbrev p1_3_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (μX μY σX σY ρ a b : ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    HasGaussianLaw (fun ω : Ω => (X ω, Y ω)) P →
    0 < σX → 0 < σY →
    (∫ ω : Ω, X ω ∂P = μX) →
    (∫ ω : Ω, Y ω ∂P = μY) →
    variance X P = σX ^ 2 →
    variance Y P = σY ^ 2 →
    corr13 P X Y = ρ →
    variance (fun ω : Ω => a * X ω - b * Y ω) P =
      a ^ 2 * σX ^ 2 + b ^ 2 * σY ^ 2 - 2 * a * b * ρ * σX * σY

end

end awesome_exams.ma212.final.y2023_spring.p1_3
