module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_4

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-4 的给定对象

题面考察二元极限
$$\lim_{(x,y)\to(0,0)}(1+\sin(xy))^{\frac{1}{x^2+y^2}}.$$
这里使用实数幂 `Real.rpow`（记作 `^`，指数为实数）。题面极限在去心邻域
`𝓝[≠] ((0 : ℝ), (0 : ℝ))` 上陈述，因此不依赖函数在原点处的约定值；
沿 $y=0$ 路径极限为 $1$，沿 $y=x$ 路径极限为 $e^{1/2}$，两者不同。
另外 $1+\sin(xy)\ge0$，故实数幂处处有定义。
-/

/-- 题设二元函数 $(1+\sin(xy))^{1/(x^2+y^2)}$。 -/
noncomputable def f14 (p : ℝ × ℝ) : ℝ :=
  (1 + Real.sin (p.1 * p.2)) ^ ((1 : ℝ) / (p.1 ^ 2 + p.2 ^ 2))

end

end awesome_exams.ma127.final.y2023_spring.p1_4
