module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_1

@[expose] public section

/-!
# MA117 2019 秋 期末 第 1(1) 题

题面：若 $k>0$，则当 $x$ 充分大时，
$\ln^{100} x < x^{0.0001} < 2^{kx}$。

记号约定：
- $\ln^{100} x$ 按微积分中幂记号的标准含义理解为 $(\ln x)^{100}$，
  不是 $\ln$ 的迭代复合；
- $x^{0.0001}$ 与 $2^{kx}$ 用 `Real.rpow` 表示实指数幂；
- “$x$ 充分大”形式化为存在正的阈值 $X>0$，使得对所有 $x>X$ 不等式成立。
-/

/- 无额外题面对象；实指数幂与对数均为 Mathlib 标准定义。 -/

end

end awesome_exams.ma117.final.y2019_fall.p1_1
