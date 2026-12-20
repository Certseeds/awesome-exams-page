module

public import awesome_exams.ma117.final.y2020_fall.p2_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-4 题（填空题）

原题面：设 $y=(\cos x)^x$（$0<x<\frac{\pi}{2}$），则 $y'(x)=
\underline{\quad\quad}$。

答案：$(\cos x)^x\left(\ln\cos x-x\tan x\right)$。

命题 `p2_4_stmt` 断言：对 $x\in(0,\pi/2)$，函数 `f2_4` 的导数为上述表达式，
其中实指数幂用 `Real.rpow` 表示。
-/

/-- 第 2-4 题：$y=(\cos x)^x$ 的导数 $y'=(\cos x)^x(\ln\cos x-x\tan x)$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) →
    deriv f2_4 x =
      f2_4 x * (Real.log (Real.cos x) - x * Real.tan x)

end

end awesome_exams.ma117.final.y2020_fall.p2_4
