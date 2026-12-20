module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-4 题（填空题）的给定对象

原题面：设 $y=(\cos x)^x$（$0<x<\frac{\pi}{2}$），则 $y'(x)=
\underline{\quad\quad}$。

答案：$(\cos x)^x\bigl(\ln\cos x-x\tan x\bigr)$。

推理：取对数 $\ln y=x\ln\cos x$，求导得
$$\frac{y'}y=\ln\cos x+x\cdot\frac{-\sin x}{\cos x}
=\ln\cos x-x\tan x,$$
故 $y'=(\cos x)^x(\ln\cos x-x\tan x)$。
-/

/-- 第 2-4 题的函数 $y(x)=(\cos x)^x$（实指数幂）。 -/
noncomputable def f2_4 (x : ℝ) : ℝ := Real.rpow (Real.cos x) x

end

end awesome_exams.ma117.final.y2020_fall.p2_4
