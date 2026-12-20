module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p9

@[expose] public section

/-!
# MA117 2021 秋 期末 第 9 题（计算题）的给定对象

原题面：计算下列积分：
- 9-1：$\int_{1/e}^{e}\dfrac{\ln^2x}{x}\,dx$；
- 9-2：$\int_1^{\sqrt2}\dfrac{1}{x^3\sqrt{x^2-1}}\,dx$；
- 9-3：$\int_1^{\infty}\dfrac{1}{x^6(x^5+4)}\,dx$；
- 9-4：$\int\dfrac{1}{(1+x+x^2)^2}\,dx$。

答案与推导：
- 9-1：$u=\ln x$，$du=dx/x$，上下限 $-1\to1$，
  $$\int_{1/e}^{e}\frac{\ln^2x}{x}\,dx=\int_{-1}^{1}u^2\,du=\frac23.$$
- 9-2：令 $x=\sec\theta$（$\theta:0\to\pi/4$），
  $dx=\sec\theta\tan\theta\,d\theta$，
  $x^3\sqrt{x^2-1}=\sec^3\theta\tan\theta$，故
  $$\int_1^{\sqrt2}\frac{dx}{x^3\sqrt{x^2-1}}
  =\int_0^{\pi/4}\cos^2\theta\,d\theta
  =\frac{\pi}{8}+\frac14.$$
- 9-3：令 $t=x^{-5}$，$x^{-6}dx=-\frac15dt$，$x^5+4=\frac{1+4t}{t}$，
  $$\int_1^{\infty}\frac{dx}{x^6(x^5+4)}
  =\frac15\int_0^1\frac{t}{1+4t}\,dt
  =\frac15\left[\frac t4-\frac1{16}\ln(1+4t)\right]_0^1
  =\frac1{20}-\frac{\ln5}{80}.$$
- 9-4：配方 $1+x+x^2=(x+\frac12)^2+\frac34$，令 $u=x+\frac12$，
  $a=\frac{\sqrt3}{2}$，利用
  $$\int\frac{du}{(u^2+a^2)^2}
  =\frac{u}{2a^2(u^2+a^2)}+\frac{1}{2a^3}\arctan\frac ua+C,$$
  得原函数
  $$F(x)=\frac{4\sqrt3}{9}\arctan\frac{2x+1}{\sqrt3}
  +\frac23\cdot\frac{x+\frac12}{x^2+x+1}+C.$$
  该式与参考答案中的
  $\frac{8}{9}\cdot\frac{x+1/2}{(4/3)(x+1/2)^2+1}$
  有理项相等（因 $(4/3)(x+1/2)^2+1=\frac43(x^2+x+1)$）。
- 注：9-2 的被积函数在 $x=1$ 处无界，但在 $[1,\sqrt2]$ 上（瑕）可积，
  Lean 中 `1/0=0` 的端点取值不影响积分值。
-/

/-- 第 9-1 题的被积函数 $\ln^2x/x$。 -/
noncomputable def integrand9_1 (x : ℝ) : ℝ := (Real.log x) ^ 2 / x

/-- 第 9-2 题的被积函数 $\dfrac1{x^3\sqrt{x^2-1}}$。 -/
noncomputable def integrand9_2 (x : ℝ) : ℝ :=
  1 / (x ^ 3 * Real.sqrt (x ^ 2 - 1))

/-- 第 9-3 题的被积函数 $\dfrac1{x^6(x^5+4)}$。 -/
noncomputable def integrand9_3 (x : ℝ) : ℝ :=
  1 / (x ^ 6 * (x ^ 5 + 4))

/-- 第 9-4 题的被积函数 $\dfrac1{(1+x+x^2)^2}$。 -/
noncomputable def integrand9_4 (x : ℝ) : ℝ :=
  1 / (1 + x + x ^ 2) ^ 2

/-- 第 9-4 题的一个原函数：
$\dfrac{4\sqrt3}{9}\arctan\dfrac{2x+1}{\sqrt3}
+\dfrac23\dfrac{x+1/2}{x^2+x+1}$。 -/
noncomputable def antideriv9_4 (x : ℝ) : ℝ :=
  (4 * Real.sqrt 3 / 9) * Real.arctan ((2 * x + 1) / Real.sqrt 3) +
    (2 / 3 : ℝ) * (x + 1 / 2) / (x ^ 2 + x + 1)

end

end awesome_exams.ma117.final.y2021_fall.p9
