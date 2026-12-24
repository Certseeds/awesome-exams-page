module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p2

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 2 题的给定函数

题面定义
$$f(x)=\begin{cases}
x^2\sin(\ln|x|), & x\ne0,\\
0, & x=0.
\end{cases}$$

原式在 $x\ne0$ 时对一切非零实数（含 $x=\pm1$）均有定义且光滑，
在 $x=0$ 处由分段定义给出 $f(0)=0$。`Real.log |x|` 在 $x\ne0$ 时与 $\ln|x|$ 一致。
-/

/-- 第 2 题的函数 $f(x)=x^2\sin(\ln|x|)$（$x\ne0$），$f(0)=0$。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (Real.log |x|)

end

end awesome_exams.ma101a.final.y2023_fall.p2
