module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-4 的给定对象

原题面：设 $Y=X^2$，随机变量 $X$ 的密度函数为
$$f_X(x)=\begin{cases}c x,&0<x<2,\\0,&\text{其它}.\end{cases}$$
(A) 求常数 $c$；(B) 求密度函数 $f_Y(y)$。

独立核算与答案：(A) 由归一化
$$1=\int_0^2 c x\,dx=2c,$$
得 $c=\frac12$，此时 $f_X(x)=\frac12 x$（$0<x<2$）。
(B) 在 $(0,2)$ 上 $y=x^2$ 严格增，故对 $0<y<4$
$$f_Y(y)=\frac{f_X(\sqrt y)}{2\sqrt y}
=\frac{\frac12\sqrt y}{2\sqrt y}=\frac14,$$
其它处为 $0$。于是 $Y\sim U(0,4)$，且
$$F_Y(y)=\begin{cases}0,&y\le0,\\\frac14y,&0<y<4,\\1,&y\ge4.\end{cases}$$

建模约定：`measureX34 c` 为密度 $\mathbf 1_{(0,2)}(x)\,c x$ 测度；
`lawY34` 为其在 $x\mapsto x^2$ 下的推前。
-/

/-- $X$ 的密度函数 $f_X(x)=\mathbf 1_{(0,2)}(x)\,c x$。 -/
noncomputable def pdfX34 (c x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then c * x else 0

/-- 由 $f_X$ 定义的测度 `measureX34 c`。 -/
noncomputable def measureX34 (c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdfX34 c x))

/-- $Y=X^2$ 的密度函数 $f_Y(y)=\frac14\mathbf 1_{(0,4)}(y)$。 -/
noncomputable def pdfY34 (y : ℝ) : ℝ :=
  if 0 < y ∧ y < 4 then (1 : ℝ) / 4 else 0

/-- $Y=X^2$ 的分布测度（$c=\frac12$ 的推前）。 -/
noncomputable def lawY34 : Measure ℝ :=
  (measureX34 ((1 : ℝ) / 2)).map (fun x : ℝ => x ^ 2)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_4
