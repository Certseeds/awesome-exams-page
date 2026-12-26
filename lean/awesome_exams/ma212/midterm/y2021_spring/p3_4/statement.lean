module

public import awesome_exams.ma212.midterm.y2021_spring.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-4

原题面：设 $Y=X^2$，随机变量 $X$ 的密度函数为
$$f_X(x)=\begin{cases}c x,&0<x<2,\\0,&\text{其它}.\end{cases}$$
(A) 求常数 $c$；(B) 求密度函数 $f_Y(y)$。

独立核算与答案：(A) 由 $\int_0^2 c x\,dx=2c=1$ 得 $c=1/2$。
(B) 对 $0<y<4$，反函数 $x=\sqrt y$、导数 $dx/dy=1/(2\sqrt y)$，故
$$f_Y(y)=\frac{f_X(\sqrt y)}{2\sqrt y}=\frac14,$$
其它处为 $0$；即 $Y\sim U(0,4)$。
-/

/-- 解答题 3-4：归一化给出 $c=1/2$，
且 $Y=X^2$ 的分布密度为 $f_Y(y)=\frac14\mathbf 1_{(0,4)}(y)$，
即 $Y\sim U(0,4)$。 -/
abbrev p3_4_stmt : Prop :=
  (∀ c : ℝ, IsProbabilityMeasure (measureX34 c) → c = 1 / 2) ∧
  IsProbabilityMeasure (measureX34 (1 / 2)) ∧
  IsProbabilityMeasure lawY34 ∧
  lawY34 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY34 y)) ∧
  lawY34 = ENNReal.ofReal ((1 : ℝ) / 4) • volume.restrict (Set.Ioo (0 : ℝ) 4)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_4
