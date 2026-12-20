module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-1

原题面：若 $f'(1)=2$，则
$$\lim_{x\to0}\frac{f(1-x)-f(1+x)}{x}=$$
(A) $2$；(B) $-2$；(C) $4$；(D) $-4$。

正确选项为 **(D)**。

计算：由 $f'(1)=2$，
$$f(1-x)-f(1+x)
  =-\bigl(f(1+x)-f(1)\bigr)+\bigl(f(1-x)-f(1)\bigr).$$
当 $x\to0$ 时，
$\dfrac{f(1+x)-f(1)}{x}\to2$，
而
$\dfrac{f(1-x)-f(1)}{x}
 =-\dfrac{f(1-x)-f(1)}{-x}\to-2$。
因此
$$\frac{f(1-x)-f(1+x)}{x}\to-2-2=-4.$$

形式化约定：
- $f'(1)=2$ 写作 `HasDerivAt f 2 1`；
- 由于极限表达式中分母为 $x$，取 $x\to0$ 的去心邻域 `𝓝[≠] 0`；
- 命题断言对任意满足 $f'(1)=2$ 的实函数 $f$，该极限等于 $-4$。
-/

/-- 第 1-1 题（正确选项 D）：若 $f'(1)=2$，则
$\displaystyle\lim_{x\to0}\frac{f(1-x)-f(1+x)}{x}=-4$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    HasDerivAt f 2 1 →
      Tendsto (fun x : ℝ => (f (1 - x) - f (1 + x)) / x)
        (𝓝[≠] 0) (𝓝 (-4 : ℝ))

end

end awesome_exams.ma117.final.y2023_fall.p1_1
