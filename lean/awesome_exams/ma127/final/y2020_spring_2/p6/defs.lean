module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p6

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）6 的给定对象

由 $a_{2k-1}=\frac1k$，$a_{2k}=-\frac1{k+2}$（$k$ 为正整数）
定义的数列 $\{a_n\}_{n=1}^{\infty}$。

在 Lean 中把数列延拓到 `ℕ` 上（令 $a_0=0$），以便用自然顺序部分和
`∑ n ∈ Finset.range N, seqA6 n` 统一表示原级数的前 $N$ 项。
-/

/-- 题设数列：$a_0=0$；对 $n\ge1$，若 $n=2k-1$ 则 $a_n=1/k$，
若 $n=2k$ 则 $a_n=-1/(k+2)$。 -/
noncomputable def seqA6 (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n % 2 = 1 then
    (1 : ℝ) / (((n + 1) / 2 : ℕ) : ℝ)
  else
    (-1 : ℝ) / (((n / 2 : ℕ) : ℝ) + 2)

end

end awesome_exams.ma127.final.y2020_spring_2.p6
