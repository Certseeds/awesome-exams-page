module

public import awesome_exams.ma117.final.y2021_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-5 题（填空题）

原题面：
$$\lim_{n\to\infty}\frac1n\left(
\sqrt{1+\cos\frac{\pi}{n}}
+\sqrt{1+\cos\frac{2\pi}{n}}
+\cdots
+\sqrt{1+\cos\frac{n\pi}{n}}\right)
=\underline{\quad\quad\quad}.$$

答案：$\dfrac{2\sqrt2}{\pi}$。

命题 `p2_5_stmt` 断言该数列极限为 $2\sqrt2/\pi$。
`sum2_5` 在 `defs.lean` 中按
$\frac1n\sum_{k=1}^{n}\sqrt{1+\cos(k\pi/n)}$ 编码（$n=0$ 处取值不影响
`atTop` 极限）；由黎曼和与
$\int_0^1\sqrt{1+\cos(\pi x)}\,dx=2\sqrt2/\pi$ 得到。
-/

/-- 第 2-5 题：$\lim_{n\to\infty}\frac1n\sum_{k=1}^{n}
\sqrt{1+\cos(k\pi/n)}=\frac{2\sqrt2}{\pi}$。 -/
abbrev p2_5_stmt : Prop :=
  Tendsto sum2_5 atTop (𝓝 (2 * Real.sqrt 2 / Real.pi))

end

end awesome_exams.ma117.final.y2021_fall.p2_5
