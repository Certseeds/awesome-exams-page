module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p7

@[expose] public section

/-!
# MA117 2018 秋 期末 第七题（分段函数的导数与导数连续性）的给定对象

题面分段函数
$$h(x)=\begin{cases}
  x^{4/3}\sin(1/x^2),&x\ne0,\\
  0,&x=0,
\end{cases}$$
定义域为 $(-\infty,+\infty)$。

**指数记号约定**：对负实数 $x$，通常微积分意义下的 $x^{4/3}$ 指实数值
$|x|^{4/3}=(x^4)^{1/3}\ge0$，而 Mathlib 的 `Real.rpow` 在负底数上按复对数分支
定义，`x ^ (4 / 3 : ℝ)` 会得到与实值幂不同的值（例如 $x<0$ 时多出因子
$\cos(4\pi/3)=-1/2$）。因此这里显式定义：
- `realPow43 x = (x ^ 4) ^ (1 / 3 : ℝ) = |x|^{4/3}`；
- `realCbrt x = x * (x ^ 2) ^ (-(1 / 3 : ℝ))`，即实立方根（奇函数），
  满足 `realCbrt x ^ 3 = x` 且对 $x\ne0$ 有
  `(realPow43)' x = (4 / 3) * realCbrt x`。
-/

/-- 实数值的 $x^{4/3}$：定义为 $(x^4)^{1/3}=|x|^{4/3}$，对所有实数 $x$ 有定义。 -/
noncomputable def realPow43 (x : ℝ) : ℝ :=
  (x ^ 4) ^ (1 / 3 : ℝ)

/-- 实立方根：定义为 $x\,(x^2)^{-1/3}$，对所有实数 $x$ 有定义，为奇函数。 -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  x * (x ^ 2) ^ (-(1 / 3 : ℝ))

/-- 第 7 题给定的分段函数 $h$。 -/
noncomputable def h (x : ℝ) : ℝ :=
  if x = 0 then 0 else realPow43 x * Real.sin (1 / (x ^ 2))

end

end awesome_exams.ma117.final.y2018_fall.p7
