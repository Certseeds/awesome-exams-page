module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_4

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2023 春 期中 填空题 2-4

原题面：
$$\lim_{x\to0}\frac{3\sin(2x)-2\sin(3x)}{6x^3+x^4}
 =\underline{\quad\quad\quad}.$$

答案：$\dfrac56$。由 Taylor 展开
$\sin u=u-\frac{u^3}{3!}+O(u^5)$：
$$3\sin(2x)-2\sin(3x)
 =\left(6x-4x^3\right)-\left(6x-9x^3\right)+O(x^5)
 =5x^3+O(x^5),$$
故极限为 $\lim_{x\to0}\frac{5x^3+O(x^5)}{6x^3+x^4}=\frac56$。

形式化约定：命题用 `Tendsto ... (𝓝[≠] 0) (𝓝 (5/6))`
表示 $x\to0$（$x\ne0$）时的极限为 $5/6$。
-/

/-- 第 2-4 题：$\lim_{x\to0}
\frac{3\sin(2x)-2\sin(3x)}{6x^3+x^4}=\frac56$。 -/
abbrev p2_4_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (3 * Real.sin (2 * x) - 2 * Real.sin (3 * x)) / (6 * x ^ 3 + x ^ 4))
    (𝓝[≠] (0 : ℝ)) (𝓝 ((5 : ℝ) / 6))

end

end awesome_exams.ma127.midterm.y2023_spring.p2_4
