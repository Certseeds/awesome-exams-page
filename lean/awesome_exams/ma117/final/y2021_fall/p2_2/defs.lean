module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_2

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-2 题（填空题）的给定对象

原题面：函数 $f(x)=\cos^4 x$ 在 $[0,\pi]$ 上的平均值是
$\underline{\quad\quad\quad}$。

答案：$\dfrac38$。

推理：平均值为
$$\frac{1}{\pi}\int_0^\pi\cos^4x\,dx.$$
由 $\cos^4x=\left(\frac{1+\cos2x}{2}\right)^2
=\frac18(3+4\cos2x+\cos4x)$，且 $\int_0^\pi\cos2x\,dx=0$、
$\int_0^\pi\cos4x\,dx=0$，故
$$\int_0^\pi\cos^4x\,dx=\frac18\cdot3\pi=\frac{3\pi}{8},$$
平均值为 $\dfrac{3}{8}$。
-/

/-- 第 2-2 题的函数 $f(x)=\cos^4x$。 -/
noncomputable def f2_2 (x : ℝ) : ℝ := (Real.cos x) ^ 4

end

end awesome_exams.ma117.final.y2021_fall.p2_2
