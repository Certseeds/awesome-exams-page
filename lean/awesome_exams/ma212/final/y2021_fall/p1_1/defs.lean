module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-1 的给定对象

原题面：设随机变量 $X$ 的概率密度为 $f(x)$，且 $f(-x)=f(x)$，$F(x)$ 是 $X$ 的
分布函数，则对任意实数 $a>0$ 有（ ）。
(A) $F(-a)=1-\int_0^a f(x)\,dx$；
(B) $F(-a)=\frac12-\int_0^a f(x)\,dx$；
(C) $F(-a)=F(a)$；
(D) $F(-a)=2F(a)-1$。

独立核算：由 $f$ 是偶函数且 $\int_{-\infty}^{+\infty}f(x)\,dx=1$，
得 $\int_0^{+\infty}f(x)\,dx=\frac12$。于是
$F(-a)=\int_{-\infty}^{-a}f(x)\,dx=\int_a^{+\infty}f(x)\,dx
=\frac12-\int_0^a f(x)\,dx$，
故正确选项为 (B)。
-/

/-- 由实值密度函数 $f$ 生成的概率测度
$\mu = \operatorname{volume.withDensity}(\operatorname{ofReal}\circ f)$。 -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

end

end awesome_exams.ma212.final.y2021_fall.p1_1
