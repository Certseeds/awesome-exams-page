module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-10 的给定对象

原题面：设 $X,Y$ 相互独立，分别服从参数为 $1$ 和 $2$ 的指数分布。
令 $Z=\max(X,Y)$，则对 $z\ge0$，$Z$ 的密度函数为
$f_Z(z)=\underline{\quad\quad\quad}$。

独立核算与答案：对 $z\ge0$，
$$F_Z(z)=P(X\le z,\ Y\le z)=(1-e^{-z})(1-e^{-2z}).$$
求导得
$$f_Z(z)=e^{-z}+2e^{-2z}-3e^{-3z}\qquad(z\ge0).$$

建模说明：`pairExp210` 为 $\mathrm{Exp}(1)$ 与 $\mathrm{Exp}(2)$ 的乘积测度；
`zMax210 p=max p.1 p.2`，`cdfZ210 z=pairExp210.real {p | max p.1 p.2 ≤ z}`，
`densityZ210` 为化简后的密度表达式。命题断言 $z\ge0$ 时的分布函数公式
以及该分布函数以 `densityZ210` 为导数。
-/

/-- 独立 $X\sim\mathrm{Exp}(1)$、$Y\sim\mathrm{Exp}(2)$ 的联合测度。 -/
noncomputable def pairExp210 : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 2)

/-- 随机变量 $Z=\max(X,Y)$。 -/
noncomputable def zMax210 (p : ℝ × ℝ) : ℝ := max p.1 p.2

/-- $Z$ 的分布函数 $F_Z(z)=P(Z\le z)$。 -/
noncomputable def cdfZ210 (z : ℝ) : ℝ :=
  pairExp210.real {p : ℝ × ℝ | zMax210 p ≤ z}

/-- $Z$ 在 $z\ge0$ 上的密度函数表达式
$e^{-z}+2e^{-2z}-3e^{-3z}$。 -/
noncomputable def densityZ210 (z : ℝ) : ℝ :=
  Real.exp (-z) + 2 * Real.exp (-(2 * z)) - 3 * Real.exp (-(3 * z))

end

end awesome_exams.ma212.midterm.y2023_fall.p2_10
