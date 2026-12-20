module

public import awesome_exams.ma117.final.y2019_fall.p4.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p4

open Filter
open scoped Topology

@[expose] public section

/-!
# 第 4 题（极限计算）

题面：(1) $\lim_{x\to0}\frac{\tan^{-1}x-x}{x\tan^2x}$；
(2) $\lim_{x\to\infty}\frac{(x+100)^{100x}}{x^{100x}}$。
结论分别为 $-1/3$ 与 $e^{10000}$。
-/

/-- 第 4(1) 题命题：
$\lim_{x\to0}\frac{\arctan x-x}{x\tan^2x}=-\frac13$。 -/
abbrev p4_1_stmt : Prop :=
  Tendsto (fun x : ℝ => (Real.arctan x - x) / (x * Real.tan x ^ 2))
    (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 3))

/-- 第 4(2) 题命题：
$\lim_{x\to\infty}\frac{(x+100)^{100x}}{x^{100x}}=e^{10000}$。 -/
abbrev p4_2_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      Real.rpow (x + 100) (100 * x) / Real.rpow x (100 * x))
    atTop (𝓝 (Real.exp 10000))

/-- 第 4 题：两个极限结论同时成立。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma117.final.y2019_fall.p4
