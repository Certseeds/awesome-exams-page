module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_3

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-3 的给定对象

原题面：设随机变量 $X\sim N(5,25)$。
(1) 计算 $P(3<X<7)$；
(2) 求 $x$ 使 $P(X>x)=0.39$；
(3) 求 $Y=e^X$ 的取值范围与密度函数。
题面附表值：$\Phi(0.26)=0.6$、$\Phi(0.28)=0.61$、$\Phi(0.30)=0.62$、
$\Phi(0.33)=0.63$、$\Phi(0.36)=0.64$、$\Phi(0.39)=0.65$、
$\Phi(0.4)=0.66$、$\Phi(0.44)=0.67$。

独立核算与答案：$X\sim N(5,5^2)$，故 $(X-5)/5\sim N(0,1)$。
(1) 标准化得
$$P(3<X<7)
=P(-0.4<Z<0.4)=2\Phi(0.4)-1.$$
按题面表值 $\Phi(0.4)=0.66$ 得 $2\times0.66-1=0.32$。
(2) $P(X>x)=1-\Phi((x-5)/5)=0.39$，故
$\Phi((x-5)/5)=0.61=\Phi(0.28)$，
按表值取 $(x-5)/5=0.28$，得 $x=5+1.4=6.4$。
(3) $Y=e^X$ 严格增，取值范围为 $(0,\infty)$。对 $y>0$，$x=\ln y$，
由密度变换公式
$$f_Y(y)=\frac{f_X(\ln y)}{y}
=\frac{1}{5y\sqrt{2\pi}}
\exp\left(-\frac{(\ln y-5)^2}{50}\right),$$
其它处为 $0$。

回忆版数值说明：附表值是四舍五入到两位小数的近似，真实值
$\Phi(0.4)\approx0.65542$、$\Phi(0.28)\approx0.61026$；因此精确的
$P(3<X<7)\approx0.31084$（按表算作 $0.32$），方程
$P(X>x)=0.39$ 的精确解约为 $x\approx6.3966$（按表算作 $6.4$）。
形式化中精确恒等式不带表值单独断言，而 $0.32$ 与 $6.4$ 的结论以
"表值作为等式前提"的条件形式陈述，避免把近似小数当作精确概率。

建模说明：`normalX33` 为 $N(5,25)$（第二参数为方差 $25$）；
`Phi33` 为标准正态分布函数 $z\mapsto P(Z\le z)$；
`lawY33` 为 $X\mapsto e^X$ 的推前测度，`pdfY33` 为其密度。
-/

/-- $X\sim N(5,25)$ 的分布测度。 -/
noncomputable def normalX33 : Measure ℝ :=
  ProbabilityTheory.gaussianReal 5 25

/-- 标准正态分布函数 $\Phi(z)=P(Z\le z)$（$Z\sim N(0,1)$）。 -/
noncomputable def Phi33 (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic z)

/-- $Y=e^X$ 的密度函数（$y>0$ 时非零）。 -/
noncomputable def pdfY33 (y : ℝ) : ℝ :=
  if 0 < y then
    1 / (5 * y * Real.sqrt (2 * Real.pi)) *
      Real.exp (-((Real.log y - 5) ^ 2) / 50)
  else 0

/-- $Y=e^X$ 的分布测度（$X$ 的分布在 $x\mapsto e^x$ 下的推前）。 -/
noncomputable def lawY33 : Measure ℝ :=
  normalX33.map (fun x : ℝ => Real.exp x)

end

end awesome_exams.ma212.midterm.y2023_fall.p3_3
