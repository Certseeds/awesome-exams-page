module

public import awesome_exams.ma117.final.y2015_fall.p6.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p6

@[expose] public section

/-!
# MA117 2015 秋 期末 第 6 题（计算题）

原题面：
$$\int\frac{x}{x^4+2x^2+5}\,dx.$$

计算：令 $u=x^2$，则 $x\,dx=\dfrac12\,du$，
$$\int\frac{x}{x^4+2x^2+5}\,dx
  =\frac12\int\frac{du}{u^2+2u+5}
  =\frac12\int\frac{du}{(u+1)^2+4}
  =\frac14\arctan\frac{u+1}{2}+C
  =\frac14\arctan\frac{x^2+1}{2}+C.$$
验证：
$$\left(\frac14\arctan\frac{x^2+1}{2}\right)'
  =\frac14\cdot\frac{1}{1+\frac{(x^2+1)^2}{4}}\cdot x
  =\frac{x}{x^4+2x^2+5}.$$

形式化约定：
- 被积函数与原函数定义在 `defs.lean` 的 `integrand6`、`antideriv6`；
- 分母 $x^4+2x^2+5=(x^2+1)^2+4>0$ 恒正，故命题对一切 $x\in\mathbb{R}$ 成立；
- 不定积分用验证原函数编码为 `HasDerivAt antideriv6 (integrand6 x) x`；
  任意常数 $C$ 省略。
-/

/-- 第 6 题：对一切实数 $x$，
$\dfrac14\arctan\dfrac{x^2+1}{2}$ 是 $\dfrac{x}{x^4+2x^2+5}$ 的原函数。 -/
abbrev p6_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt antideriv6 (integrand6 x) x

end

end awesome_exams.ma117.final.y2015_fall.p6
