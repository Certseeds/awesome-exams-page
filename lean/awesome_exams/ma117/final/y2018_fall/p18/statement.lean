module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p18

@[expose] public section

/-!
# MA117 2018 秋 期末 第十八题（函数方程与导数）

原题面：Suppose that the function $f(x)$ is defined on $(-\infty,+\infty)$,
and satisfies the following properties:
- (1) $f(a+b)=f(a)\cdot f(b)$ for any $a,b\in(-\infty,+\infty)$；
- (2) $f(0)=1$；
- (3) $f$ is differentiable at $x=0$.

Show that $f'(x)=f'(0)\cdot f(x)$ for any $x\in(-\infty,+\infty)$.

证明思路：固定 $x\in\mathbb R$，由 (1) 与 (2)，
$$f(x+h)=f(x)f(h),\qquad f(h)-f(0)=f(h)-1,$$
于是
$$f'(x)=\lim_{h\to0}\frac{f(x+h)-f(x)}{h}
  =f(x)\lim_{h\to0}\frac{f(h)-f(0)}{h}
  =f(x)f'(0),$$
其中第三步使用 $f$ 在 $0$ 处可微。该式同时说明 $f$ 在任意 $x$ 处可微且
导数值为 $f'(0)f(x)$。

形式化约定：

- 题设 (1) 写作 `∀ a b : ℝ, f (a + b) = f a * f b`；
- 题设 (2) 写作 `f 0 = 1`；
- 题设 (3) “$f$ 在 $0$ 处可微”写作 `DifferentiableAt ℝ f 0`；
- 结论写作对一切 $x\in\mathbb R$，
  `HasDerivAt f (deriv f 0 * f x) x`（`deriv f 0` 即 $f'(0)$）；
- 命题以“对所有满足三条性质的 $f$”的全称形式陈述。
-/

/-- 第 18 题：若 $f:\mathbb R\to\mathbb R$ 满足
$f(a+b)=f(a)f(b)$、$f(0)=1$ 且在 $0$ 处可微，则对一切 $x\in\mathbb R$，
$f'(x)=f'(0)f(x)$（且 $f$ 在 $x$ 处可微）。 -/
abbrev p18_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ a b : ℝ, f (a + b) = f a * f b) →
    f 0 = 1 →
    DifferentiableAt ℝ f 0 →
    ∀ x : ℝ, HasDerivAt f (deriv f 0 * f x) x

end

end awesome_exams.ma117.final.y2018_fall.p18
