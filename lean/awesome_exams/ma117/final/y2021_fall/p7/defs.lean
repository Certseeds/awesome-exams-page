module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p7

@[expose] public section

/-!
# MA117 2021 秋 期末 第 7 题（计算题）的给定对象

原题面：求使反常积分
$$\int_0^{\infty}\frac{e^{-x}}{x^p}\,dx$$
收敛的所有 $p$ 值。

答案：$p<1$。

推理：
- 在 $x\to+\infty$ 端：对任意实数 $p$，存在 $M$ 使 $e^{-x}/x^p\le e^{-x/2}$
  （$x$ 充分大时 $x^{-p}\le e^{x/2}$），而 $\int_1^\infty e^{-x/2}\,dx$ 收敛，
  故无穷远端对一切 $p$ 都收敛；
- 在 $x\to0^+$ 端：$e^{-x}/x^p\sim x^{-p}$（$e^{-x}\to1$），
  由极限比较判别法，$\int_0^1 e^{-x}/x^p\,dx$ 与
  $\int_0^1 x^{-p}\,dx$ 同敛散；后者当且仅当 $p<1$ 收敛。
综上，原反常积分收敛当且仅当 $p<1$。

由于被积函数在 $(0,+\infty)$ 上恒正，反常积分收敛等价于其在 $(0,+\infty)$
上 Lebesgue 可积，命题用 `IntegrableOn ... (Set.Ioi 0)` 编码。
-/

/-- 第 7 题的被积函数 $e^{-x}/x^p=e^{-x}\cdot x^{-p}$。 -/
noncomputable def integrand7 (p x : ℝ) : ℝ :=
  Real.exp (-x) / Real.rpow x p

end

end awesome_exams.ma117.final.y2021_fall.p7
