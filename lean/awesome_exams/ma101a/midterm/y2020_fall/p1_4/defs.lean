module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_4

@[expose] public section

/-- 称函数 `f : ℝ → ℝ` 的导数在开区间 `(a, b)` 上**有界**，如果存在实数 `M`，
使得对任意 `x ∈ (a, b)` 都有 `|deriv f x| ≤ M`。

这里 `deriv f` 是 Lean/Mathlib 的全局导数：在 `f` 可导的点处它与数学上的导数
`f'` 一致；本定义只考察 `x ∈ (a, b)`，配合题设“`f` 在 `(a, b)` 上可导”即得到
通常意义下的“`f'` 在 `(a, b)` 上有界”。注意当 `a < b` 时 `(a, b)` 非空，
此时该条件等价于“存在非负的 `M` 使 `|deriv f x| ≤ M` 对一切 `x ∈ (a, b)` 成立”。 -/
def DerivBoundedOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ M

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_4
