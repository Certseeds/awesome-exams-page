module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-4 的给定对象

题面求极限
$$\lim_{x\to0}\frac{e^{-x-\frac{x^2}{2}}-1+2x-\sin x}{x^3}.$$
这里 `f24` 为商函数；在 $x=0$ 处分母为零，Lean 中除零取 $0$，
但极限只依赖去心邻域，故不影响命题。
-/

/-- 第 2-4 题的函数
$\dfrac{e^{-x-x^2/2}-1+2x-\sin x}{x^3}$。 -/
noncomputable def f24 (x : ℝ) : ℝ :=
  (Real.exp (-x - x ^ 2 / 2) - 1 + 2 * x - Real.sin x) / x ^ 3

end

end awesome_exams.ma127.final.y2025_spring.p2_4
