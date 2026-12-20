module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p3

@[expose] public section

/-!
# MA117 2019 秋 期末 第 3 题

题面：设
$$f(x)=\begin{cases}
a\sin x, & x\le \frac{\pi}{4},\\
1+b\tan x, & \frac{\pi}{4}<x<\frac{\pi}{2}
\end{cases}$$
在 $x=\frac{\pi}{4}$ 处可微，求 $a,b$。

计算：连续性给出 $a\sin\frac{\pi}{4}=1+b\tan\frac{\pi}{4}$，即
$\frac{a}{\sqrt2}=1+b$；左右导数相等给出
$a\cos\frac{\pi}{4}=b\sec^2\frac{\pi}{4}$，即
$\frac{a}{\sqrt2}=2b$。解得 $b=1$，$a=2\sqrt2$。

形式化约定：
- 用总函数 `piecewiseF a b : ℝ → ℝ` 在 $\mathbb{R}$ 上延拓题面分段表达式；
  在 $x=\frac{\pi}{4}$ 的局部邻域内完全等于题面两侧表达式
  （右侧取 $x$ 接近 $\frac{\pi}{4}$，不触及 $x\ge\frac{\pi}{2}$），
  故该点的可微性不受区间外延拓影响；
- 结论写为“$f$ 在 $\frac{\pi}{4}$ 可微”与“$a=2\sqrt2\land b=1$”的等价。
-/

/-- 第 3 题的分段函数（延拓到整个 $\mathbb{R}$）。 -/
noncomputable def piecewiseF (a b : ℝ) : ℝ → ℝ :=
  fun x => if x ≤ Real.pi / 4 then a * Real.sin x else 1 + b * Real.tan x

end

end awesome_exams.ma117.final.y2019_fall.p3
