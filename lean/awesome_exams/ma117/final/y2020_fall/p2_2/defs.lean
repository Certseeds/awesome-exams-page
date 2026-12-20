module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-2 题（填空题）的给定对象

原题面：设 $f'(0)=3,\ f''(0)=5,\ f'(1)=-4,\ f''(1)=-7$，令 $g(x)=f(\ln x)$，
则 $g''(1)=\underline{\quad\quad}$。

答案：$2$。

推理：在 $x>0$ 上，
$$g'(x)=f'(\ln x)\cdot\frac1x,\qquad
g''(x)=\frac{f''(\ln x)-f'(\ln x)}{x^2}.$$
代入 $x=1$（$\ln1=0$）得
$g''(1)=f''(0)-f'(0)=5-3=2$。
$f'(1),f''(1)$ 的值是干扰项，不影响结果。
-/

/-- $f$ 在 $a$ 附近处处可导且 $f'$ 在 $a$ 处可导（即 $f''(a)$ 存在）。 -/
def TwiceDifferentiableAt2_2 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) ∧ DifferentiableAt ℝ (deriv f) a

/-- 复合函数 $g(x)=f(\ln x)$。 -/
noncomputable def g2_2 (f : ℝ → ℝ) (x : ℝ) : ℝ := f (Real.log x)

end

end awesome_exams.ma117.final.y2020_fall.p2_2
