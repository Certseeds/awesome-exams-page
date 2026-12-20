module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_3

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-3 题（填空题）的给定对象

原题面：函数 $f(x)=\sin^3 x$ 在 $[0,\pi]$ 上的平均值是
$\underline{\quad\quad}$。

答案：$\frac{4}{3\pi}$。

推理：平均值为
$$\frac{1}{\pi-0}\int_0^\pi\sin^3x\,dx.$$
令 $u=\cos x$，
$$\int_0^\pi\sin^3x\,dx
=\int_0^\pi(1-\cos^2x)\sin x\,dx
=\int_{-1}^{1}(1-u^2)\,du
=\left[u-\frac{u^3}{3}\right]_{-1}^{1}=\frac43.$$
故平均值为 $\frac{4}{3\pi}$。
-/

/-- 第 2-3 题的函数 $f(x)=\sin^3x$。 -/
noncomputable def f2_3 (x : ℝ) : ℝ := (Real.sin x) ^ 3

end

end awesome_exams.ma117.final.y2020_fall.p2_3
