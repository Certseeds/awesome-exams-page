module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p4

@[expose] public section

/-!
# MA127 2022 春 期末 第四题的给定对象

题面：利用 Taylor 级数求
$$\lim_{n\to\infty}\left(n^3\sin\frac2n-2n^2\right).$$
这里把序列从 `n + 1` 重新编号（不影响 $n\to\infty$ 时的极限）。
-/

/-- 第 4 题中的数列项
$(n+1)^3\sin\frac{2}{n+1}-2(n+1)^2$。 -/
noncomputable def seq4 (n : ℕ) : ℝ :=
  (n + 1 : ℝ) ^ 3 * Real.sin (2 / (n + 1 : ℝ)) - 2 * (n + 1 : ℝ) ^ 2

end

end awesome_exams.ma127.final.y2022_spring.p4
