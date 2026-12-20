module

public import awesome_exams.ma117.final.y2015_fall.p2_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_4

@[expose] public section

/-!
# MA117 2015 秋 期末 填空题 2-4

原题面：
$$\int\frac{\sin x}{\cos^3 x}\,dx=\underline{\quad\quad\quad}.$$

答案：$\dfrac{1}{2\cos^2 x}+C$（也写成 $\dfrac12\sec^2 x+C$）。

计算：令 $u=\cos x$，则 $du=-\sin x\,dx$，
$$\int\frac{\sin x}{\cos^3 x}\,dx
  =-\int u^{-3}\,du=\frac{1}{2u^2}+C
  =\frac{1}{2\cos^2 x}+C.$$
验证：$\dfrac{d}{dx}\dfrac{1}{2\cos^2 x}
  =\dfrac{\sin x}{\cos^3 x}$。

形式化约定：
- 被积函数与原函数定义在 `defs.lean` 的 `integrand24`、`antideriv24`；
- 不定积分用“验证原函数”编码为 `HasDerivAt antideriv24 (integrand24 x) x`；
- 原函数在 $\cos x\ne0$ 的任意开区间上成立，故前提为 `Real.cos x ≠ 0`；
  任意常数 $C$ 省略（只断言某个确定的原函数）。
-/

/-- 第 2-4 题：对一切满足 $\cos x\ne0$ 的实数 $x$，
$\dfrac{1}{2\cos^2 x}$ 是 $\dfrac{\sin x}{\cos^3 x}$ 的原函数，
即 $\left(\dfrac{1}{2\cos^2 x}\right)'=\dfrac{\sin x}{\cos^3 x}$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ x : ℝ, Real.cos x ≠ 0 →
    HasDerivAt antideriv24 (integrand24 x) x

end

end awesome_exams.ma117.final.y2015_fall.p2_4
