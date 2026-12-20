module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p6

@[expose] public section

/-!
# MA117 2018 秋 期末 第六题（极限计算）的给定对象

题面两个函数：
$$g_1(x)=\frac{x-\sin x}{1-\sec x}=\frac{x-\sin x}{1-1/\cos x},\qquad
  g_2(x)=x^{\frac{x}{1-x}}.$$
其中 $g_2$ 的实幂函数用 Mathlib 的 `Real.rpow` 表示。
-/

/-- 6(1) 中的函数 $g_1(x)=\dfrac{x-\sin x}{1-\sec x}$。 -/
noncomputable def g1 (x : ℝ) : ℝ :=
  (x - Real.sin x) / (1 - 1 / Real.cos x)

/-- 6(2) 中的函数 $g_2(x)=x^{\frac{x}{1-x}}$。 -/
noncomputable def g2 (x : ℝ) : ℝ :=
  Real.rpow x (x / (1 - x))

end

end awesome_exams.ma117.final.y2018_fall.p6
