module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_2

@[expose] public section

open Filter Topology

/-!
# 2019 秋 MA117 期中 第 2-2 题（选择题）

原题面：设 $f(x)$ 在 $x=0$ 可导且 $f(0)=0$，
求 $\lim_{x \to 0} \dfrac{x^{2} f(x)-2 f(x^{3})}{x^{3}}$。

- (A) $-2 f'(0)$
- (B) $-f'(0)$
- (C) $f'(0)$
- (D) $0$

官方答案：B。

极限值为 $-f'(0)$：在 `x ≠ 0` 时被积式拆为 `f x / x - 2 * (f (x^3) - f 0) / x^3`，
两项差商极限分别为 `deriv f 0` 与 `deriv f 0`，故总和为 `-(deriv f 0)`。
-/

/-- 第 2-2 题：`f` 在 `0` 可导且 `f 0 = 0` 时，
极限等于 `-deriv f 0`（选项 B）。 -/
abbrev p2_2_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    DifferentiableAt ℝ f 0 →
      f 0 = 0 →
      Filter.Tendsto (fun x : ℝ => (x ^ 2 * f x - 2 * f (x ^ 3)) / x ^ 3)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(deriv f 0)))

end

end awesome_exams.ma117.midterm.y2019_fall.p2_2
