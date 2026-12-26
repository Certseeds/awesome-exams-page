module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-4 的给定对象

原题面：设 $X\sim N(0,1)$。
(1) 求 $Y=e^X$ 的概率密度函数；
(2) 求 $Y=X^2+1$ 的概率密度函数。

独立核算与答案：$X$ 的密度为
$\varphi(x)=\frac1{\sqrt{2\pi}}e^{-x^2/2}$。
(1) 对 $y>0$，$x=\ln y$、$dx/dy=1/y$，由变量变换公式
$$f_Y(y)=\frac{\varphi(\ln y)}{y}
=\frac{1}{y\sqrt{2\pi}}\exp\!\left(-\frac{(\ln y)^2}{2}\right);$$
$y\le0$ 时为 $0$（对数正态密度）。
(2) 对 $y>1$，令 $u=y-1>0$，$x=\pm\sqrt{u}$，两支合并给出
$$f_Y(y)=\frac{\varphi(\sqrt{y-1})}{2\sqrt{y-1}}
+\frac{\varphi(-\sqrt{y-1})}{2\sqrt{y-1}}
=\frac{1}{\sqrt{2\pi(y-1)}}\exp\!\left(-\frac{y-1}{2}\right);$$
$y\le1$ 时为 $0$（$X^2\sim\chi^2_1$ 平移 $1$）。

建模约定：`normal34` 为 $N(0,1)$（`gaussianReal` 第二参数为方差 $1$）；
`lawExpX34`、`lawSquarePlusOne34` 分别为 $e^X$、$X^2+1$ 在 `normal34`
下的推前分布测度；`pdfExpX34`、`pdfSquarePlusOne34` 为相应密度公式。
-/

/-- 标准正态分布测度 $N(0,1)$。 -/
noncomputable def normal34 : Measure ℝ :=
  gaussianReal (0 : ℝ) (1 : ℝ≥0)

/-- $Y=e^X$ 的分布测度（推前测度）。 -/
noncomputable def lawExpX34 : Measure ℝ :=
  normal34.map (fun x : ℝ => Real.exp x)

/-- $Y=X^2+1$ 的分布测度（推前测度）。 -/
noncomputable def lawSquarePlusOne34 : Measure ℝ :=
  normal34.map (fun x : ℝ => x ^ 2 + 1)

/-- $Y=e^X$ 的概率密度函数（$y>0$ 时为对数正态密度，其余为 $0$）。 -/
noncomputable def pdfExpX34 (y : ℝ) : ℝ :=
  if 0 < y then
    1 / (y * Real.sqrt (2 * Real.pi)) *
      Real.exp (-((Real.log y) ^ 2) / 2)
  else 0

/-- $Y=X^2+1$ 的概率密度函数（$y>1$ 时非零，其余为 $0$）。 -/
noncomputable def pdfSquarePlusOne34 (y : ℝ) : ℝ :=
  if 1 < y then
    1 / Real.sqrt (2 * Real.pi * (y - 1)) *
      Real.exp (-(y - 1) / 2)
  else 0

end

end awesome_exams.ma212.midterm.y2025_spring.p3_4
