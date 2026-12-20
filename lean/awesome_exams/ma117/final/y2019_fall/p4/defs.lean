module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real -- shake: keep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p4

@[expose] public section

/-!
# MA117 2019 秋 期末 第 4 题

题面：求下列极限：
(1) $\lim_{x\to0}\frac{\tan^{-1}x-x}{x\tan^2x}$；
(2) $\lim_{x\to\infty}\frac{(x+100)^{100x}}{x^{100x}}$。

说明：
- $\tan^{-1}x$ 按微积分记号理解为反正切 `Real.arctan x`；
- (1) 的结论为 $-1/3$；
- (2) 的结论为 $e^{10000}$（因为
  $\left(\frac{x+100}{x}\right)^{100x}
  =\left[\left(1+\frac{100}{x}\right)^{x/100}\right]^{10000}\to e^{10000}$）；
- 实指数幂用 `Real.rpow`。
-/

/- 无额外题面对象；极限、`Real.arctan`、`Real.rpow` 均为 Mathlib 标准定义。 -/

end

end awesome_exams.ma117.final.y2019_fall.p4
