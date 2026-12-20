module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p11

@[expose] public section

/-!
# MA117 2019 秋 期末 第 11 题

题面：设 $f(x)$ 可微且 $f'(x)>0$ 在 $(0,+\infty)$ 上成立。令
$$F(x)=\int_{\frac1x}^{1} x f(u)\,du
  +\int_{1}^{\frac1x}\frac{f(u)}{u^2}\,du.$$

关于第一个积分的口径说明：$u$ 是积分变量，题面中 $x$ 写在积分号内
（$xf(u)$），本形式化保留字面定义
$$F(x)=\int_{\frac1x}^{1} x f(u)\,du
  +\int_{1}^{\frac1x}\frac{f(u)}{u^2}\,du,$$
在证明中由 `intervalIntegral.integral_const_mul` 将 $x$ 提到积分号外。
定义域取 $x>0$（因为出现 $1/x$，且题设 $f'>0$ 在 $(0,\infty)$ 上）。

计算：
- 一阶导数
  $$F'(x)=\int_{\frac1x}^{1}f(u)\,du
    +f\!\left(\frac1x\right)\left(\frac1x-1\right)
    =\int_{\frac1x}^{1}f(u)\,du-f\!\left(\frac1x\right)\left(1-\frac1x\right).$$
  若 $x>1$，则 $1/x<1$，被积函数 $f(u)-f(1/x)>0$ 对 $u\in(1/x,1)$；
  若 $0<x<1$，则 $1/x>1$，改写为
  $\int_1^{1/x}(f(1/x)-f(u))\,du>0$。故 $F'(x)>0$ 对一切 $x>0,x\ne1$，
  $F'(1)=0$，从而 $F$ 在 $(0,\infty)$ 上严格单调递增，没有递减开区间。
- 二阶导数
  $$F''(x)=-\frac{1-x}{x^3}f'\!\left(\frac1x\right)
    =\frac{x-1}{x^3}f'\!\left(\frac1x\right),$$
  故 $F''(x)>0$ 当 $x>1$，$F''(x)<0$ 当 $0<x<1$；
  即 $y=F(x)$ 的图像在 $(1,+\infty)$ 上向上凹（严格凸），
  在 $(0,1)$ 上向下凹（严格凹）。

形式化约定：
- `F f x` 按题面字面定义 $\int_{1/x}^{1} x f(u)\,du+\int_{1}^{1/x}\frac{f(u)}{u^2}\,du$ 实现；
- 假设 $f$ 在 $(0,\infty)$ 上可微且 `deriv f x > 0`；
- `p11_1_stmt` 断言 $F$ 在 $(0,\infty)$ 上严格递增、一阶导数符号
  $F'>0$ 于 $(0,1)$ 与 $(1,\infty)$、$F'(1)=0$；
- `p11_2_stmt` 断言 $F$ 在 $(1,\infty)$ 上严格凸、在 $(0,1)$ 上严格凹，
  以及二阶导数符号 $F''>0$ 于 $(1,\infty)$、$F''<0$ 于 $(0,1)$、$F''(1)=0$。
-/

/-- 第 11 题的函数
$F(x)=\int_{1/x}^{1} x f(u)\,du+\int_{1}^{1/x}\frac{f(u)}{u^2}\,du$。 -/
noncomputable def F (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in ((1 : ℝ) / x)..(1 : ℝ), x * f u) +
    ∫ u in (1 : ℝ)..((1 : ℝ) / x), f u / u ^ 2

end

end awesome_exams.ma117.final.y2019_fall.p11
