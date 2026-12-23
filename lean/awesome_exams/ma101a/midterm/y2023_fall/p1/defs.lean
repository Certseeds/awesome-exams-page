module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p1

open Filter

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 1 题（计算题 1-1~1-7）的给定对象

- 1-5 的函数：严格按题面以数列极限定义
  $$f(x)=\lim_{n\to\infty}\left(1+\frac{|x|}{n}\right)^{\frac{n}{x}},$$
  在 Lean 中用 `limUnder atTop` 编码，不预先硬编码闭式 $e^{|x|/x}$。
-/

/-- 1-5 中的函数：$f(x)=\lim_{n\to\infty}(1+|x|/n)^{n/x}$（用 `limUnder atTop` 直接刻画）。 -/
noncomputable abbrev f (x : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => Real.rpow (1 + |x| / (n : ℝ)) ((n : ℝ) / x))

end

end awesome_exams.ma101a.midterm.y2023_fall.p1
