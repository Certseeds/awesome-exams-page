module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2021 春 期中 第一大题 1-2

原题面：$\lim_{x \rightarrow \infty, y \rightarrow \infty} \left(1+\frac{1}{x}\right)^{\frac{x}{x+y}}$

形式化说明：
- 参考答案按 $x \to +\infty, y \to +\infty$ 给出，极限值为 $1$。
- 使用 `Filter.atTop` 作为 $(x, y)$ 在 $\mathbb{R} \times \mathbb{R}$（字典序无关，积序拓扑与积滤子一致）上的滤子，
  即二元联合滤子 `Filter.atTop` on `ℝ × ℝ`（对应 $x$ 与 $y$ 同时趋于 $+\infty$ 的独立上界条件）。
- 幂运算为实数幂 `Real.rpow`（记作 `^`）。在 `Filter.atTop` 下最终有 $1 + 1/x > 0$，
  故底数非正时 `Real.rpow` 的特殊定义不影响该极限。
-/

/-- 1-2 的极限命题：$(x, y)$ 同时沿 `atTop`（即 $x \to +\infty, y \to +\infty$）趋向无穷时，
$(1 + 1/x)^{x/(x+y)} \to 1$。 -/
abbrev p1_2_stmt : Prop :=
  Tendsto (Function.uncurry fun x y : ℝ => (1 + 1 / x : ℝ) ^ (x / (x + y) : ℝ))
    Filter.atTop (𝓝 (1 : ℝ))

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_2
