module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p5

open Filter MeasureTheory
open scoped Topology

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 5 题（证明题：积分极限）

原题面：$f_n(x) = e^{-x} \left(1 + \frac{x}{n}\right)^n$，求证：
$$\lim_{n \to \infty} \int_0^1 \left| f_n(x) - e^{-\frac{x^2}{2n}} \right| dx = 0.$$

形式化约定：
- 数列极限用 `Filter.Tendsto ... atTop`；
- 积分用 `intervalIntegral`：`∫ x in (0:ℝ)..1, ...`；
- 幂 $(1+x/n)^n$ 使用自然数次幂 `^ n`，$n=0$ 时的值不影响 `atTop` 极限。
-/

/-- 第 5 题命题：$\int_0^1 |f_n(x)-e^{-x^2/(2n)}|\,dx\to0$。 -/
abbrev p5_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      ∫ x in (0 : ℝ)..1,
        |Real.exp (-x) * (1 + x / (n : ℝ)) ^ n -
          Real.exp (-x ^ 2 / (2 * (n : ℝ)))|)
    atTop (𝓝 0)

end

end awesome_exams.ma101a.final.y2025_fall.p5
