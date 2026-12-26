module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p5

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第五大题的定义

题面：对正整数 $n$，定义 $f_n(x) = \dfrac{\sin(nx)}{1+nx}$。
- 5-1：证明级数 $\sum_{n=1}^{\infty} f_n(x)$ 在 $[0, \pi/2]$ 上不一致收敛；
- 5-2：证明对任意 $\delta \in (0, \pi/2)$，级数 $\sum_{n=1}^{\infty} f_n(x)$ 在 $[\delta, \pi/2]$ 上一致收敛。

建模说明：
- 通项定义为 `f n x = Real.sin (n * x) / (1 + n * x)`，其中 `n : ℕ` 由 Lean 自动嵌入 `ℝ`。
  当 $n = 0$ 时 `f 0 x = 0`（分母 `1 + 0 * x = 1`，分子 `Real.sin 0 = 0`），
  因此从 `n = 0` 起求和与从正整数 `n = 1` 起求和只相差恒为零的第 $0$ 项，不影响一致收敛性。
- `partialSum N x = ∑ n ∈ Finset.range N, f n x` 为前 $N$ 项部分和（对应 $\sum_{n=0}^{N-1} f_n(x)$，
  与 $\sum_{n=1}^{N-1} f_n(x)$ 相等）。
-/

/-- 第 $n$ 项函数 $f_n(x) = \dfrac{\sin(nx)}{1+nx}$（对自然数 $n : \mathbb{N}$ 定义，`n = 0` 时恒为 $0$）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (n * x) / (1 + n * x)

/-- 函数项级数的部分和序列 $S_N(x) = \sum_{n=0}^{N-1} f_n(x) = \sum_{n=1}^{N-1} f_n(x)$。 -/
noncomputable def partialSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, f n x

end

end awesome_exams.ma203a.final.y2022_fall_a.p5
