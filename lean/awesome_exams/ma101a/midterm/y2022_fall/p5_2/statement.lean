module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 5-2 题（判断题）

原题面：若存在 $k \in \mathbb{N}^+$，使得对任意 $\varepsilon > 0$，存在正整数 $N$ 满足，
当 $n > N$ 时，总有 $|a_{n+k} - a_n| < \varepsilon$，则数列 $\{a_n\}$ 收敛。

该判断为**假**。反例：$a_n = (-1)^n$，$k = 2$。此时 $a_{n+2} - a_n = 0$ 对一切 $n$ 成立，
故对任意 $\varepsilon > 0$ 取 $N = 0$ 即有 $|a_{n+2} - a_n| < \varepsilon$；
但 $(-1)^n$ 不收敛（在 $1$ 与 $-1$ 之间振荡）。

形式化约定：
- 数列 `a : ℕ → ℝ`；
- “$\exists k \in \mathbb{N}^+$” 写成 `∃ k : ℕ, 0 < k`（$\mathbb{N}$ 中 `0 < k` 即正整数）；
- “对任意 $\varepsilon > 0$，存在正整数 $N$，当 $n > N$ 时……” 写成
  `∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n → |a (n + k) - a n| < ε`；
  其中 `n > N` 写作 `N < n`；`N` 取自然数（额外要求 $N > 0$ 与该条件等价，
  因为若 $N$ 可行则 $N + 1$ 也可行）；
- “$\{a_n\}$ 收敛” 写成 `∃ L : ℝ, Tendsto a atTop (𝓝 L)`；
- 原全称断言 “若存在这样的 $k$ 则收敛” 的量词结构为
  `∀ a, (∃ k, 0 < k ∧ ...) → ∃ L, Tendsto a atTop (𝓝 L)`；
  本题答案为“否”，故命题取该全称断言的否定 `¬ (...)`，
  它经典等价于存在反例。
-/

/-- 第 5-2 题（判断题，答案“错”）：原命题“存在 $k \in \mathbb{N}^+$ 使
$|a_{n+k} - a_n| \to 0$ 蕴含 $\{a_n\}$ 收敛”**不成立**。 -/
abbrev p5_2_stmt : Prop :=
  ¬ (∀ (a : ℕ → ℝ),
      (∃ k : ℕ, 0 < k ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n → |a (n + k) - a n| < ε) →
      ∃ L : ℝ, Tendsto a atTop (𝓝 L))

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_2
