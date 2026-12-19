module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p2

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 2 题的给定函数

题面定义
$$f(x)=\begin{cases}
x^2\sin\dfrac{1}{\ln|x|}, & x\ne0,\\
0, & x=0.
\end{cases}$$

注意原式在 $x=\pm1$ 处因 $\ln|x|=0$ 而无定义；Lean 中实数除法约定
$1/0=0$，故 `f` 在这些点取 `0`，但命题 `p2_stmt` 在求导公式中明确排除
$|x|\ne1$。`Real.log |x|` 按 Mathlib 约定在 $x\ne0$ 时与 $\ln|x|$ 一致。
-/

/-- 第 2 题的函数 $f(x)=x^2\sin(1/\ln|x|)$（$x\ne0$），$f(0)=0$。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / Real.log |x|)

end

end awesome_exams.ma101a.final.y2023_fall.p2
