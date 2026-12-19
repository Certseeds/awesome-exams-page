module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 2 题（证明题）

原题面：用 $\varepsilon-N$ 语言证明 $\lim_{n\to+\infty}\cos\frac1n=1$。

$\varepsilon-N$ 语言是证明方法要求；形式化命题只表达结论
$\lim_{n\to\infty}\cos(1/n)=1$，写为
`Tendsto (fun n : ℕ => Real.cos (1 / (n : ℝ))) atTop (𝓝 1)`。
（在 `atTop` 滤子下只需考虑充分大的 $n$；$n=0$ 处 Lean 约定 $1/0=0$，不影响极限。）
-/

/-- 第 2 题命题：$\lim_{n\to\infty}\cos\frac1n=1$。 -/
abbrev p2_stmt : Prop :=
  Tendsto (fun n : ℕ => Real.cos (1 / (n : ℝ))) atTop (𝓝 1)

end

end awesome_exams.ma101a.final.y2020_fall.p2
