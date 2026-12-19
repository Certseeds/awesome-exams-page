module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p3

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 3 题（计算题 3-1、3-2）

- 3-1：求 $\lim_{x\to0}\dfrac{e^x+e^{-x}-2}{1-\cos x}$，极限为 $2$；
- 3-2：求 $\lim_{n\to\infty}\dfrac1n\sum_{k=1}^n\sin^3\dfrac{k\pi}{n}$，
  该黎曼和极限等于 $\int_0^1\sin^3(\pi x)\,dx=\dfrac{4}{3\pi}$。

形式化约定：
- $x\to0$ 且分母在 $0$ 处为 $0$ 时使用去心邻域 `𝓝[≠] 0`；
- 3-2 的和用 `Finset.Icc 1 n` 编码 $\sum_{k=1}^n$，并将 $k,n$ 显式转为实数；
- 数列指标 $n : \mathbb{N}$，极限沿 `atTop`。
-/

/-- 3-1：$\lim_{x\to0}\frac{e^x+e^{-x}-2}{1-\cos x}=2$。 -/
abbrev p3_1_stmt : Prop :=
  Tendsto
    (fun x : ℝ => (Real.exp x + Real.exp (-x) - 2) / (1 - Real.cos x))
    (𝓝[≠] 0) (𝓝 2)

/-- 3-2：$\lim_{n\to\infty}\frac1n\sum_{k=1}^n\sin^3\frac{k\pi}{n}=\frac{4}{3\pi}$。 -/
abbrev p3_2_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 3)
    atTop (𝓝 (4 / (3 * Real.pi)))

/-- 第 3 题：两小问结论的合取。 -/
abbrev p3_stmt : Prop := p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma101a.final.y2020_fall.p3
