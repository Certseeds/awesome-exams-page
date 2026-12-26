module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_5

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2021 春 期中 选择题 1-5

原题面：$\lim_{(x,y)\to(0,0)}(1+xy)^{1/(x^2+y^2)}$
(A) $0$；(B) $1$；(C) $e$；(D) 不存在。

答案：**(D) 极限不存在**。沿 $y=x$ 有
$(1+x^2)^{1/(2x^2)}\to e^{1/2}$，
沿 $y=-x$ 有 $(1-x^2)^{1/(2x^2)}\to e^{-1/2}$，
两条路径极限不同。

形式化约定：
- 用实幂 `x ^ y`（即 `Real.rpow`）表示 $(1+xy)^{1/(x^2+y^2)}$；
  在原点附近 $1+xy>0$，故与通常实幂一致；
- 命题断言不存在极限 $L$，即在去心邻域 `𝓝[≠] (0,0)` 上
  不存在 `Tendsto` 极限（正确选项 (D)）。
-/

/-- 第 1-5 题（正确选项 D）：$(1+xy)^{1/(x^2+y^2)}$ 在 $(0,0)$ 处极限不存在。 -/
abbrev p1_5_stmt : Prop :=
  ¬ ∃ L : ℝ,
    Tendsto
      (fun p : ℝ × ℝ => (1 + p.1 * p.2) ^ ((1 : ℝ) / (p.1 ^ 2 + p.2 ^ 2)))
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

end

end awesome_exams.ma127.midterm.y2021_spring.p1_5
