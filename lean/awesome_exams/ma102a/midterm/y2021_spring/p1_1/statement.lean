module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2021 春 期中 第一大题 1-1

原题面：$\lim_{(x,y) \rightarrow (0,0)} \frac{e^{x}+e^{y}}{\cos x-\sin y}$

形式化说明：使用二元邻域滤子 `𝓝 (0 : ℝ × ℝ)` 表示 `(x, y) → (0, 0)` 的趋向极限，
极限值为 `2`（分子趋于 `2`，分母趋于 `1 ≠ 0`，函数在 `(0, 0)` 连续）。
-/

/-- 1-1 的极限命题：$\lim_{(x,y)\to(0,0)} \frac{e^x+e^y}{\cos x-\sin y} = 2$。 -/
abbrev p1_1_stmt : Prop :=
  Tendsto (fun p : ℝ × ℝ => (Real.exp p.1 + Real.exp p.2) / (Real.cos p.1 - Real.sin p.2))
    (𝓝 (0 : ℝ × ℝ)) (𝓝 (2 : ℝ))

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_1
