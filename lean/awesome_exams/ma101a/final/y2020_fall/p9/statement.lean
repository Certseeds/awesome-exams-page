module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p9

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 9 题（证明题）

原题面：设 $f$ 在 $[0,1]$ 上连续，求证
$$
\lim_{n\to+\infty}\int_0^1 2n x(1-x^2)^{n-1} f(x)\,dx=f(0).
$$

形式化约定：
- $f$ 在 $[0,1]$ 上连续写成 `ContinuousOn f (Set.Icc 0 1)`；
- 积分使用 `intervalIntegral`，核函数
  $K_n(x)=2nx(1-x^2)^{n-1}$ 中的 $n-1$ 取自然数指数（在 `atTop` 下只依赖
  充分大的 $n\ge1$，故与实数指数写法极限相同）；
- 结论写为 `Tendsto (fun n => ∫ x in 0..1, K_n x * f x) atTop (𝓝 (f 0))`。
-/

/-- 第 9 题：近似恒等核 $2nx(1-x^2)^{n-1}$ 的积分极限为 $f(0)$。 -/
abbrev p9_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    Tendsto
      (fun n : ℕ => ∫ x in (0 : ℝ)..1,
        2 * (n : ℝ) * x * (1 - x ^ 2) ^ (n - 1 : ℕ) * f x)
      atTop (𝓝 (f 0))

end

end awesome_exams.ma101a.final.y2020_fall.p9
