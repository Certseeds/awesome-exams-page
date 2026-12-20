module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_5

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-5 题（填空题）的给定对象

原题面：
$$\lim_{n\to\infty}\frac1n\left(
\sqrt{1+\cos\frac{\pi}{n}}
+\sqrt{1+\cos\frac{2\pi}{n}}
+\cdots
+\sqrt{1+\cos\frac{n\pi}{n}}\right)
=\underline{\quad\quad\quad}.$$

答案：$\dfrac{2\sqrt2}{\pi}$。

推理：原式为函数 $g(x)=\sqrt{1+\cos(\pi x)}$ 在 $[0,1]$ 上取右端点
$x_k=k/n$ 的黎曼和（步长 $1/n$），故极限为
$$\int_0^1\sqrt{1+\cos(\pi x)}\,dx.$$
当 $x\in[0,1]$ 时 $\cos(\pi x/2)\ge0$，且
$1+\cos(\pi x)=2\cos^2(\pi x/2)$，故
$\sqrt{1+\cos(\pi x)}=\sqrt2\cos(\pi x/2)$。于是
$$\int_0^1\sqrt2\cos\frac{\pi x}{2}\,dx
=\sqrt2\cdot\frac{2}{\pi}
\left[\sin\frac{\pi x}{2}\right]_0^1
=\frac{2\sqrt2}{\pi}.$$
-/

/-- 第 2-5 题的和式
$\dfrac1n\sum_{k=1}^{n}\sqrt{1+\cos\dfrac{k\pi}{n}}$。 -/
noncomputable def sum2_5 (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 n,
      Real.sqrt (1 + Real.cos ((k : ℝ) * Real.pi / (n : ℝ)))

end

end awesome_exams.ma117.final.y2021_fall.p2_5
