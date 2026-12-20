module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-5 题（填空题）的给定对象

原题面：若 $f''(a)$ 存在且 $f'(a)\ne0$，则
$$\lim_{x\to a}\left(\frac1{f'(a)(x-a)}-\frac1{f(x)-f(a)}\right)
=\underline{\quad\quad}.$$

答案：$\frac{f''(a)}{2f'(a)^2}$。

推理：令 $h=x-a$，$b=f'(a)$。由 $f''(a)$ 存在（Peano 二阶展开）
$f(a+h)-f(a)=bh+\frac12f''(a)h^2+o(h^2)$，故
$$\frac1{f(a+h)-f(a)}
=\frac1{bh+\frac12f''(a)h^2+o(h^2)}
=\frac1{bh}-\frac{f''(a)}{2b^2}+o(1),$$
于是
$$\frac1{bh}-\frac1{f(a+h)-f(a)}\longrightarrow\frac{f''(a)}{2b^2}.$$
-/

/-- $f$ 在 $a$ 附近可导且 $f''(a)$ 存在（$f'$ 在 $a$ 处可导）。 -/
def TwiceDifferentiableAt2_5 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) ∧ DifferentiableAt ℝ (deriv f) a

end

end awesome_exams.ma117.final.y2020_fall.p2_5
