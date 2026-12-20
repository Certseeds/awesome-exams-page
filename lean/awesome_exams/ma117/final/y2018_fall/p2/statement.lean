module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p2

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第二大题

原题面：将
$$\lim_{n\to\infty}\frac{1}{n\sqrt{2n}}
  \bigl(\sqrt1+\sqrt3+\cdots+\sqrt{2n-1}\bigr)$$
表示为定积分，并求该积分的值。

解答：令 $x_k=\dfrac{2k-1}{2n}$，则原式等于
$$\frac1n\sum_{k=1}^{n}\sqrt{\frac{2k-1}{2n}}
  =\frac1n\sum_{k=1}^{n}\sqrt{x_k}.$$
这是 $[0,1]$ 上 $n$ 等分、取中点 $x_k=\frac{k-1/2}{n}$ 的黎曼和，故极限为
$$\int_0^1\sqrt x\,dx=\left.\frac23x^{3/2}\right|_0^1=\frac23.$$

形式化约定：

- 数列极限用 `Tendsto ... atTop`；
- 命题第一部分断言该数列极限等于定积分 $\int_0^1\sqrt x\,dx$；
- 第二部分断言该定积分的值为 $2/3$；
- 和式范围用 `Finset.Icc 1 n`；$n=0$ 时按 Lean 约定取值，不影响 `atTop` 极限。
-/

/-- 第二题：和式极限等于定积分 $\int_0^1\sqrt x\,dx$，且该积分为 $2/3$。 -/
abbrev p2_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      (1 / ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) *
        ∑ k ∈ Finset.Icc 1 n, Real.sqrt (2 * (k : ℝ) - 1))
    atTop (𝓝 (∫ x in (0 : ℝ)..1, Real.sqrt x)) ∧
  (∫ x in (0 : ℝ)..1, Real.sqrt x = 2 / 3)

end

end awesome_exams.ma117.final.y2018_fall.p2
