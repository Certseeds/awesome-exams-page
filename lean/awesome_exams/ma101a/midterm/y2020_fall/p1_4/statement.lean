module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_4

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 1-4 题（判断题）

原题面：若函数 $f$ 在 $[a, b]$ 上连续，在 $(a, b)$ 上可导，则 $f'$ 在 $(a, b)$ 上有界。

该断言为**假**。反例：在 $[0, 1]$ 上取 $f(x) = \sqrt{x}$。它在 $[0, 1]$ 上连续、
在 $(0, 1)$ 上可导，且 $f'(x) = \frac{1}{2\sqrt{x}}$ 在 $(0, 1)$ 上无界（$x \to 0^+$
时趋于 $+\infty$）。因此原全称断言不成立；本命题形式化其否定，即
“存在 `a < b` 与函数 `f` 满足题设条件，但 `f'` 在 `(a, b)` 上无界”；
等价地，存在这样的反例 `f`，使得对每个 `M : ℝ` 都有某个 `x ∈ (a, b)` 满足
`|deriv f x| > M`。注意这并不只是说“对所有满足题设的 `f` 不存在统一界 `M`”。

形式化约定：
- 函数取 `f : ℝ → ℝ`，区间端点取 `a b : ℝ`，并显式要求 `a < b`（保证闭区间非退化、
  开区间非空）；
- “$f$ 在 $[a,b]$ 上连续” 写成 `ContinuousOn f (Set.Icc a b)`；
- “$f$ 在 $(a,b)$ 上可导” 写成 `DifferentiableOn ℝ f (Set.Ioo a b)`；
- “$f'$ 在 $(a,b)$ 上有界” 写成 `DerivBoundedOn f a b`，即
  `∃ M : ℝ, ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ M`（见 `defs.lean`）；
  `deriv f` 是 Mathlib 全局导数，在可导点处等于数学导数 `f'`。
-/

/-- 第 1-4 题（判断题，答案“错”）：原全称断言“对任意 `a < b` 与函数
`f : ℝ → ℝ`，若 `f` 在 `[a, b]` 上连续且 `f` 在 `(a, b)` 上可导，则 `f'` 在
`(a, b)` 上有界”不成立。 -/
abbrev p1_4_stmt : Prop :=
  ¬ (∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ),
      ContinuousOn f (Set.Icc a b) →
        DifferentiableOn ℝ f (Set.Ioo a b) → DerivBoundedOn f a b)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_4
