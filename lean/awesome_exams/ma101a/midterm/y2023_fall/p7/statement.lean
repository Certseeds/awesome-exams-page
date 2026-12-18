module

public import awesome_exams.ma101a.midterm.y2023_fall.p7.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 7 题（证明题：严格单调连续函数的黎曼和平均）

原题面：设 $f(x)$ 是 $[0,1]$ 上严格单调的连续函数. 证明：存在 $\xi\in[0,1]$，
使得
$$
\lim_{n\to\infty}\frac{1}{2^n}\left(f\left(\frac{1}{2^n}\right)+
f\left(\frac{2}{2^n}\right)+\cdots+f\left(\frac{2^n}{2^n}\right)\right)=f(\xi).
$$

形式化约定：
- 函数取 `f : ℝ → ℝ`；题面「$f$ 在 $[0,1]$ 上连续」写成
  `ContinuousOn f (Set.Icc (0 : ℝ) 1)`；
- 题面「$f$ 在 $[0,1]$ 上严格单调」未指定递增/递减方向，按通常含义编码为
  `StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∨ StrictAntiOn f (Set.Icc (0 : ℝ) 1)`，
  同时涵盖严格递增与严格递减两种情形；
- 和式与平均量由 `defs.lean` 中的 `avg f n` 给出：
  `avg f n = (∑ k ∈ Finset.Icc 1 (2^n), f (k / 2^n)) / 2^n`，其中求和指标
  `k : ℕ`、$1\le k\le 2^n$，自变量 `(k : ℝ) / (2 : ℝ) ^ n` 为实数点；
  $n=0$ 时 `avg f 0 = f 1`，无空和或除零问题（$2^n>0$）；
- 极限 $\lim_{n\to\infty}$ 写成
  `Tendsto (fun n : ℕ => avg f n) atTop (𝓝 (f ξ))`，
  `atTop` 是 $n\to\infty$ 的滤子，`𝓝` 是点邻域滤子；$n$ 取 `ℕ`；
- 结论「存在 $\xi\in[0,1]$」写成 `∃ ξ ∈ Set.Icc (0 : ℝ) 1, ...`；
- 本单元只陈述存在性命题 `p7_stmt`，不写证明。
-/

/-- 第 7 题命题：若 $f:\mathbb{R}\to\mathbb{R}$ 在 $[0,1]$ 上连续且严格单调
（严格递增或严格递减），则存在 $\xi\in[0,1]$，使得
$\frac{1}{2^n}\sum_{k=1}^{2^n}f(k/2^n)\to f(\xi)$（$n\to\infty$）。 -/
abbrev p7_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      (StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∨
        StrictAntiOn f (Set.Icc (0 : ℝ) 1)) →
      ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => avg f n) atTop (𝓝 (f ξ))

end

end awesome_exams.ma101a.midterm.y2023_fall.p7
