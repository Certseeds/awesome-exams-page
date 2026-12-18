module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_2

@[expose] public section

open Filter
open scoped Topology

/-- 第 1 题 (1-2)（判断题，答案“错”）：

原题断言：若 $\lim_{h \to 0} \frac{f(x+h^2)-f(x)}{h^2}$ 存在，则 $f$ 在 $x$ 处连续。
该断言为假。本命题断言以下全称断言不成立：对任意函数 `f : ℝ → ℝ` 与任意 `x : ℝ`，
若存在 `L : ℝ` 使得 `(f (x + h^2) - f x) / h^2` 沿 `h → 0`（`h ≠ 0`）收敛到 `L`，
则 `f` 在 `x` 处连续。

反例：取 `x = 0` 与阶跃函数 `f t = if t < 0 then 1 else 0`（即 `t ≥ 0` 时取 `0`，
`t < 0` 时取 `1`）。对 `h ≠ 0` 有 `h^2 > 0`，故 `f (0 + h^2) = 0 = f 0`，差商
`(f (0 + h^2) - f 0) / h^2 = 0` 恒成立，极限存在（`L = 0`）；但 `f` 在 `0` 处不连续
（沿 `t → 0^-` 有 `f t = 1 → 1 ≠ 0 = f 0`）。关键在于 `h^2 ≥ 0`，该极限只探测 `x`
的右侧，因此不能推出 `f` 在 `x` 处左连续，从而不能推出连续。 -/
abbrev p1_2_stmt : Prop :=
  ¬ (∀ (f : ℝ → ℝ) (x : ℝ),
      (∃ L : ℝ, Tendsto (fun h : ℝ => (f (x + h ^ 2) - f x) / (h ^ 2)) (𝓝[≠] 0) (𝓝 L)) →
        ContinuousAt f x)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_2
