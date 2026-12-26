module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p9

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2021 春 期中 第九题（数列极限）

原题面：求
$$\lim_{n\to\infty}\left((n^2-n)e^{1/n}-\sqrt{n^4+1}\right).$$

答案：$-\dfrac12$。展开
$$e^{1/n}=1+\frac1n+\frac{1}{2n^2}+\frac{1}{6n^3}+O(n^{-4}),$$
故
$$(n^2-n)e^{1/n}=n^2-\frac12-\frac1{3n}+O(n^{-2}),$$
而
$$\sqrt{n^4+1}=n^2+\frac{1}{2n^2}+O(n^{-6}),$$
两式相减得极限为 $-\frac12$。

形式化约定：
- 命题对 `n : ℕ` 的自然数列断言 `Tendsto ... atTop (𝓝 (-1/2))`；
- 表达式按原题顺序为 $(n^2-n)e^{1/n}-\sqrt{n^4+1}$。
-/

/-- 第 9 题：$\lim_{n\to\infty}\left((n^2-n)e^{1/n}-\sqrt{n^4+1}\right)=-\frac12$。 -/
abbrev p9_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((n : ℝ) ^ 2 - (n : ℝ)) * Real.exp (1 / (n : ℝ)) -
        Real.sqrt ((n : ℝ) ^ 4 + 1))
    atTop (𝓝 ((-1 : ℝ) / 2))

end

end awesome_exams.ma127.midterm.y2021_spring.p9
