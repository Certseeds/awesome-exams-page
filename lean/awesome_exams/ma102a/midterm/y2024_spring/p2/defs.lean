module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p2

@[expose] public section

/-!
# MA102a 2024 春 期中 第二大题的给定对象

讨论当实数 $\alpha$ 取何值时，极限
$\lim_{(x, y) \to (0, 0)} f^{\alpha-1}(x, y)\sin\frac{1}{x^2+y^2}$
存在，其中 $f(x, y)=\max\{|x|, |y|\}$，若极限存在，求其值。

这里使用实指数幂 `Real.rpow`（记作 `^`），
并用去心邻域滤子 `𝓝[≠] (0 : ℝ × ℝ)` 表达二元函数在原点的极限，
排除原点处取值的影响。
-/

/-- 极限表达式：$(\max\{|x|,|y|\})^{\alpha-1}\sin\frac{1}{x^2+y^2}$。 -/
noncomputable def limExpr (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (max |p.1| |p.2|) ^ (α - 1) * Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))

end

end awesome_exams.ma102a.midterm.y2024_spring.p2
