module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2015 秋 期末 填空题 2-1

原题面：
$$\lim_{n\to\infty}\frac{\pi}{n}
\left[\cos^2\frac{\pi}{n}+\cos^2\frac{2\pi}{n}+\cdots
+\cos^2\frac{(n-1)\pi}{n}+\cos^2\pi\right]=\underline{\quad\quad\quad}.$$

答案：$\dfrac{\pi}{2}$。

计算：原式为 $\displaystyle\frac{\pi}{n}\sum_{k=1}^{n}\cos^2\frac{k\pi}{n}$，
正是函数 $\cos^2 x$ 在 $[0,\pi]$ 上取右端点 $x_k=k\pi/n$ 的黎曼和（步长 $\pi/n$），
故极限为
$$\int_0^\pi \cos^2 x\,dx=\frac{\pi}{2}.$$

形式化约定：
- 用 `Tendsto ... atTop` 编码 $n\to\infty$ 的数列极限；
- 和式用 `∑ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2`；
- 命题直接断言极限值为 `Real.pi / 2`（$n=0$ 处的取值不影响 `atTop` 极限）。
-/

/-- 第 2-1 题：$\displaystyle\lim_{n\to\infty}\frac{\pi}{n}
\sum_{k=1}^{n}\cos^2\frac{k\pi}{n}=\frac{\pi}{2}$。 -/
abbrev p2_1_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      (Real.pi / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n,
          Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2)
    atTop (𝓝 (Real.pi / 2))

end

end awesome_exams.ma117.final.y2015_fall.p2_1
