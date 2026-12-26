module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-4 的给定对象

原题面：随机变量 $X$ 的密度函数为
$$f_X(x)=\begin{cases}1-|x|,&-1\le x\le1,\\0,&\text{其他}.\end{cases}$$
求其分布函数在 $x=\frac12$ 处的值。选项：
(A) $\frac18$、(B) $\frac38$、(C) $\frac58$、(D) $\frac78$。

独立核算与答案：先算
$$F(0)=\int_{-1}^{0}(1-|x|)\,dx=\int_{-1}^{0}(1+x)\,dx=\frac12.$$
再算
$$F\!\left(\frac12\right)-F(0)
=\int_0^{1/2}(1-x)\,dx
=\left[x-\frac{x^2}{2}\right]_0^{1/2}
=\frac12-\frac18=\frac38.$$
故 $F(1/2)=\frac12+\frac38=\frac78$，正确选项为 (D)。
密度在 $[-1,1]$ 上的积分为
$\int_{-1}^{1}(1-|x|)\,dx=1$，确为概率密度。

建模约定：`measure14` 是由密度 `density14` 对 Lebesgue 测度做
`withDensity` 得到的概率测度，分布函数值为 `measure14.real (Set.Iic x)`。
-/

/-- 密度函数 $f_X(x)=(1-|x|)\mathbf 1_{[-1,1]}(x)$。 -/
noncomputable def density14 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 - |x| else 0

/-- 由密度 `density14` 诱导的概率测度。 -/
noncomputable def measure14 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (density14 x))

end

end awesome_exams.ma212.midterm.y2025_spring.p1_4
