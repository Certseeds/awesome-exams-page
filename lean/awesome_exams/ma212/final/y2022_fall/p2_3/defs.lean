module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-3 的给定概念

原题面：已知随机变量 $X$ 的密度函数为
$$f(x)=Ae^{-x^2+2x-1},\qquad -\infty<x<\infty,$$
其中 $A$ 为常数，则 $E[X^2]$ 的具体的值
$=\underline{\quad\quad\quad}$。

独立计算：$-x^2+2x-1=-(x-1)^2$，与正态密度
$\frac{1}{\sigma\sqrt{2\pi}}e^{-(x-\mu)^2/(2\sigma^2)}$ 比较得
$\mu=1$，$2\sigma^2=1$ 即 $\sigma^2=1/2$，且归一化要求 $A=1/\sqrt\pi$。
于是
$$E[X^2]=\operatorname{Var}(X)+(E[X])^2=\frac12+1=\frac32.$$

形式化约定：密度函数与相应测度由 `pdf23`、`densityMeasure23` 定义，
归一化条件写成 `densityMeasure23 A Set.univ = 1`。
-/

/-- 2-3 的密度函数 $f_A(x)=Ae^{-x^2+2x-1}$。 -/
noncomputable def pdf23 (A x : ℝ) : ℝ :=
  A * Real.exp (-(x ^ 2) + 2 * x - 1)

/-- 由密度 $f_A$ 诱导的测度。 -/
noncomputable def densityMeasure23 (A : ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf23 A x))

end

end awesome_exams.ma212.final.y2022_fall.p2_3
