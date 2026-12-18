module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p4

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 4 题（三角和数列）的给定对象

原题面（四、（本题满分 15 分））：

> 设
> $$
> a_n = \sum_{i=1}^n \sin \frac{i}{n^2}, \quad b_n = \sum_{i=1}^n \frac{i}{n^2}, \quad
> c_n = \sum_{i=1}^n \tan \frac{i}{n^2}, \quad (n = 1, 2, \dots)
> $$
> 4-1 证明：$a_n < b_n < c_n$
> 4-2 求 $\lim \limits_{n \to \infty} \frac{a_n}{c_n}$
> 4-3 求 $\lim \limits_{n \to \infty} a_n$
> （注：本题可以直接使用关于 $\sin x$，$x$ 与 $\tan x$ 的不等式）

定义约定与陷阱：

- 三个数列 `a`、`b`、`c` 均以自然数 `n : ℕ` 为指标、取值于 `ℝ`，
  使用 `∑ i ∈ Finset.Icc (1 : ℕ) n, ...` 表示题面的 $\sum_{i=1}^n$。
- 每个被加项中 $i$、$n$ 均先强制转换为实数再运算，并显式写作
  `(i : ℝ) / (n : ℝ) ^ 2`；注意 `(n : ℝ) ^ 2` 是实数平方（对 `n : ℕ`
  不会误用自然数幂，二者在本定义中数值相同，但显式转换可避免类型推断歧义）。
- 允许 `n = 0`：此时 `Finset.Icc (1 : ℕ) 0 = ∅`，三个空和都取 `0`（Lean 中
  `Finset.sum` 在空集上为 `0`），因此 `(n : ℝ) ^ 2 = 0` 虽在形式上出现，
  求和体内并不会真正对 `0` 做除法；题面只定义 $n = 1, 2, \dots$，而
  `atTop` 下的极限与 4-1 中的前提 `1 ≤ n` 均只关心充分大的（或至少为 1 的）
  $n$，故 `n = 0` 处的取值不影响任何结论。
- 三角函数使用 `Real.sin`、`Real.tan`；它们在 Lean 中都是全函数（`Real.tan`
  按 `Real.sin / Real.cos` 定义），故无需附加定义域假设。
- 本文件设置 `autoImplicit = false`（见 `lakefile.toml`），所有变量均显式
  标注类型（如 `(n : ℕ)`、`(i : ℕ)`）。
-/

/-- 题目中的数列 $a_n = \sum_{i=1}^n \sin \frac{i}{n^2}$（`n = 0` 时为空和 `0`）。 -/
noncomputable def a (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ) n, Real.sin ((i : ℝ) / (n : ℝ) ^ 2)

/-- 题目中的数列 $b_n = \sum_{i=1}^n \frac{i}{n^2}$（`n = 0` 时为空和 `0`）。 -/
noncomputable def b (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ) n, (i : ℝ) / (n : ℝ) ^ 2

/-- 题目中的数列 $c_n = \sum_{i=1}^n \tan \frac{i}{n^2}$（`n = 0` 时为空和 `0`）。 -/
noncomputable def c (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ) n, Real.tan ((i : ℝ) / (n : ℝ) ^ 2)

end

end awesome_exams.ma101a.midterm.y2024_fall.p4
