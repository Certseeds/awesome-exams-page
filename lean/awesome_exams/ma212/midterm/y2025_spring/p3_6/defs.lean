module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-6 的给定对象

原题面：随机向量 $(X,Y)$ 的联合分布函数为
$$F(x,y)=\begin{cases}c(1-e^{-2x})(1-e^{-3y}),&0<x,\ 0<y,\\0,&\text{otherwise},\end{cases}$$
其中 $c$ 为常数。
(1) 求常数 $c$ 及联合概率密度函数 $f$；
(2) 求 $X$ 与 $Y$ 的边缘概率密度 $f_X,f_Y$，判断 $X,Y$ 是否独立并说明理由；
(3) 计算 $P(1<X<3,1<Y<2)$。

独立核算与答案：由 $\lim_{x,y\to\infty}F(x,y)=c=1$ 得 $c=1$。
对 $x>0,y>0$ 求混合偏导得联合密度
$$f(x,y)=2e^{-2x}\cdot3e^{-3y}=6e^{-2x-3y}.$$
它恰为 $\mathrm{Exp}(2)$ 与 $\mathrm{Exp}(3)$ 的密度之积，故可取联合测度为
$$\mu=\mathrm{Exp}(2)\otimes\mathrm{Exp}(3).$$
于是
$$f_X(x)=2e^{-2x}\ (x>0),\qquad f_Y(y)=3e^{-3y}\ (y>0),$$
其他处为 $0$；且 $f(x,y)=f_X(x)f_Y(y)$，故 $X,Y$ 独立。最后
$$P(1<X<3,\ 1<Y<2)
=(e^{-2}-e^{-6})(e^{-3}-e^{-6}).$$

建模约定：`pair36` 是 `expMeasure 2`（速率 $2$）与 `expMeasure 3`（速率 $3$）
的乘积概率测度；`cdf36` 为其联合分布函数；`cdfFormula36 c` 是题面形状；
`jointPDF36` 是联合密度；`jointMeasure36` 是相应 `withDensity` 测度；
`marginalX36`、`marginalY36` 为按联合密度积分得到的边缘密度。
-/

/-- 独立 $X\sim\mathrm{Exp}(2)$、$Y\sim\mathrm{Exp}(3)$ 的乘积测度。 -/
noncomputable def pair36 : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure (2 : ℝ)).prod
    (ProbabilityTheory.expMeasure (3 : ℝ))

/-- 联合分布函数 $F(x,y)=P(X\le x,Y\le y)$。 -/
noncomputable def cdf36 (x y : ℝ) : ℝ :=
  pair36.real {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y}

/-- 题面形状的分布函数
$c(1-e^{-2x})(1-e^{-3y})$（$x>0,y>0$），其他为 $0$。 -/
noncomputable def cdfFormula36 (c x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    c * (1 - Real.exp (-(2 * x))) * (1 - Real.exp (-(3 * y)))
  else 0

/-- 联合概率密度 $f(x,y)=6e^{-2x-3y}$（$x>0,y>0$），其他为 $0$。 -/
noncomputable def jointPDF36 (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    6 * Real.exp (-(2 * x + 3 * y))
  else 0

/-- 由联合密度诱导的平面测度。 -/
noncomputable def jointMeasure36 : Measure (ℝ × ℝ) :=
  volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 p.1 p.2))

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R} f(x,y)\,dy$。 -/
noncomputable def marginalX36 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF36 x y ∂volume

/-- $Y$ 的边缘密度 $f_Y(y)=\int_{\mathbb R} f(x,y)\,dx$。 -/
noncomputable def marginalY36 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF36 x y ∂volume

end

end awesome_exams.ma212.midterm.y2025_spring.p3_6
