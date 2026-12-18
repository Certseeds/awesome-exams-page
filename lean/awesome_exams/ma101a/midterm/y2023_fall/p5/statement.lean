module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p5

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 5 题（证明题：方程根的存在性）

原题面：证明：关于 $x$ 的方程
$$e^x+x^3-2x+1=0$$
至少有一个实数解。

形式化约定：
- 命题为 `∃ x : ℝ, Real.exp x + x^3 - 2 * x + 1 = 0`；
- `Real.exp` 为自然指数；$x^3$ 用 `x ^ 3`；
- 证明思路：$g(x)=e^x+x^3-2x+1$ 连续；$g(0)=2>0$，
  $g(-2)=e^{-2}-3<0$；由介值定理存在 $x\in(-2,0)$ 使 $g(x)=0$。
-/

/-- 第 5 题命题：方程 $e^x+x^3-2x+1=0$ 至少有一个实根。 -/
abbrev p5_stmt : Prop :=
  ∃ x : ℝ, Real.exp x + x ^ 3 - 2 * x + 1 = 0

end

end awesome_exams.ma101a.midterm.y2023_fall.p5
