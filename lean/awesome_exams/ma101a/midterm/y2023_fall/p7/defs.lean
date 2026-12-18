module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p7

open scoped BigOperators

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 7 题（证明题：严格单调连续函数的黎曼和平均）

原题面：设 $f(x)$ 是 $[0,1]$ 上严格单调的连续函数. 证明：存在 $\xi\in[0,1]$，
使得
$$
\lim_{n\to\infty}\frac{1}{2^n}\left(f\left(\frac{1}{2^n}\right)+
f\left(\frac{2}{2^n}\right)+\cdots+f\left(\frac{2^n}{2^n}\right)\right)=f(\xi).
$$

本文件定义题面中出现的平均量 `avg`（右端点黎曼和除以 $2^n$）以及相关编码约定；
命题本身见 `statement.lean`。

形式化约定：
- 题面中的和式 $\sum_{k=1}^{2^n} f(k/2^n)$ 写成
  `∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f ((k : ℝ) / (2 : ℝ) ^ n)`；
  求和指标 $k:\mathbb{N}$ 取 $1,\dots,2^n$，其中 `(2 : ℕ) ^ n` 是求和上界，
  与实数分母 `(2 : ℝ) ^ n` 的类型刻意区分；
- 平均量 `avg f n` 定义为上述和式除以 `(2 : ℝ) ^ n`；$2^n>0$，故无除零问题；
  $n=0$ 时上界 $2^0=1$，和式仅含 $k=1$ 一项，`avg f 0 = f 1`，不会出现空和；
- 题面 $n\to\infty$ 中的 $n$ 取 `n : ℕ`，点 $k/2^n$ 经
  `(k : ℝ) / (2 : ℝ) ^ n` 在实数中计算；
- 「$f$ 在 $[0,1]$ 上严格单调」按通常含义编码为严格递增或严格递减的析取：
  `StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∨ StrictAntiOn f (Set.Icc (0 : ℝ) 1)`
  （题面未指定单调方向，故保留两种方向）；
- `Set.Icc (0 : ℝ) 1` 表示闭区间 $[0,1]$。
-/

/-- 题面中的平均量
$$\frac{1}{2^n}\left(f\left(\frac{1}{2^n}\right)+\cdots+
f\left(\frac{2^n}{2^n}\right)\right)
=\frac{1}{2^n}\sum_{k=1}^{2^n}f\left(\frac{k}{2^n}\right).$$

求和指标 $k$ 取 $1,\dots,2^n$（`Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n)`），
函数自变量为实数 `(k : ℝ) / (2 : ℝ) ^ n`，最后除以正数 `(2 : ℝ) ^ n`。 -/
noncomputable def avg (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f ((k : ℝ) / (2 : ℝ) ^ n)) / (2 : ℝ) ^ n

end

end awesome_exams.ma101a.midterm.y2023_fall.p7
