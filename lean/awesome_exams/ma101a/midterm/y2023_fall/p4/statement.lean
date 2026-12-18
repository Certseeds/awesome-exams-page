module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p4

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 4 题（判断数列是否收敛）

原题面：设 $a_n=\sin 1+\frac{1}{2}\sin\frac{1}{2}+\cdots+\frac{1}{n}\sin\frac{1}{n}$。
请判断数列 $\{a_n\}$ 是否收敛，并证明你的结论。

该判断为**收敛**：$\sin(1/k)\le 1/k$，故通项 $\frac1k\sin\frac1k\le\frac1{k^2}$，
部分和单调递增且以 $\sum 1/k^2$ 为界，单调有界必收敛。

形式化约定：
- 部分和写成 `fun n : ℕ => ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) * Real.sin (1 / (k : ℝ))`；
  `n : ℕ`、`k=1..n`；`n=0` 为空和，不影响 `atTop`；
- “数列收敛”写成 `∃ L : ℝ, Tendsto (部分和) atTop (𝓝 L)`（存在有限实数极限）；
- 判断结论为“收敛”（不是发散）。
-/

/-- 第 4 题命题：部分和数列 $a_n=\sum_{k=1}^n \frac1k\sin\frac1k$ 收敛。 -/
abbrev p4_stmt : Prop :=
  ∃ L : ℝ,
    Tendsto
      (fun n : ℕ =>
        ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / (k : ℝ)) * Real.sin (1 / (k : ℝ)))
      atTop (𝓝 L)

end

end awesome_exams.ma101a.midterm.y2023_fall.p4
