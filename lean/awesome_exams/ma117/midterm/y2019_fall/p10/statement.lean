module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p10

@[expose] public section

/-!
# 2019 秋 MA117 期中 第十大题

题面：（用 Rolle 定理证明拉格朗日中值定理。）设 $f(x)$ 在 $[a,b]$ 上连续，
在 $(a,b)$ 内可导，证明存在 $c\in(a,b)$ 使得
$$f'(c)=\frac{f(b)-f(a)}{b-a}.$$

证明思路（Rolle 定理）：构造辅助函数
$\phi(x)=f(x)-\alpha x-\beta$，其中 $\alpha=\frac{f(b)-f(a)}{b-a}$，
$\beta=\frac{b f(a)-a f(b)}{b-a}$（或 $\beta=f(a)-\alpha a$），则 $\phi\in C[a,b]$、
在 $(a,b)$ 内可导且 $\phi(a)=\phi(b)=0$，由 Rolle 定理存在 $c\in(a,b)$ 使 $\phi'(c)=0$。
-/

/-- 第 10 题命题：拉格朗日中值定理。 -/
abbrev p10_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
    ContinuousOn f (Set.Icc a b) →
    DifferentiableOn ℝ f (Set.Ioo a b) →
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a)

end

end awesome_exams.ma117.midterm.y2019_fall.p10
