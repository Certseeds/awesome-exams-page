module

public import awesome_exams.ma102a.final.y2024_spring.p2.defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p2

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期末 第 2 题

题面：计算积分
$$\iiint_D \frac{dx\,dy\,dz}{(2+x+y)^2},$$
其中 $D=\{(x,y,z):x\ge 0,\ y\ge 0,\ z\ge 0,\ x+y+z\le 1\}$。

形式化约定：

- `D` 为 `defs.lean` 中定义的三维区域，积分使用标准体积测度上的 Bochner 集合积分；
- 结论为精确值 $5\ln(3/2)-2$。
-/

/-- 第 2 题：三重积分 $\iiint_D \frac{dx\,dy\,dz}{(2+x+y)^2}=5\ln\frac32-2$。 -/
abbrev p2_stmt : Prop :=
  ∫ p in D, integrand p = 5 * Real.log (3 / 2) - 2

end

end awesome_exams.ma102a.final.y2024_spring.p2
