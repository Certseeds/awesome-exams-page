module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p4

@[expose] public section

open Filter Topology
open scoped Topology

/-!
# 2019 秋 MA117 期中 第四大题

题面：求极限
`lim_{x → 1} (sin(5x)/x + (x³ + x² - 2)/(x² + 2x - 3))`
与
`lim_{n → ∞} (1/n) Σ_{k=1}^n √(1 - (k/n)²)`。

极限值分别为 `sin 5 + 5/4` 与 `π / 4`。
第 4-1 题在 `x = 1` 处分母为零，故使用去心邻域 `𝓝[≠] 1` 表达极限。
-/

/-- 第 4-1 题：函数在 `x → 1`（去心邻域）时的极限为 `sin 5 + 5 / 4`。 -/
abbrev p4_1_stmt : Prop :=
  Tendsto (fun x : ℝ => Real.sin (5 * x) / x + (x ^ 3 + x ^ 2 - 2) / (x ^ 2 + 2 * x - 3))
    (𝓝[≠] (1 : ℝ)) (𝓝 (Real.sin 5 + 5 / 4))

/-- 第 4-2 题：黎曼和数列极限等于 `π / 4`。 -/
abbrev p4_2_stmt : Prop :=
  Tendsto
    (fun n : ℕ => (1 / (n : ℝ)) *
      (Finset.Icc 1 n).sum (fun k : ℕ => Real.sqrt (1 - ((k : ℝ) / (n : ℝ)) ^ 2)))
    atTop (𝓝 (Real.pi / 4))

end

end awesome_exams.ma117.midterm.y2019_fall.p4
