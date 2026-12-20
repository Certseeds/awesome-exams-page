module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_4

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-4 的给定对象

题面反常积分的被积函数为
$$\frac{\arctan x}{x^{k+\frac12}\left(1+x^{k-\frac12}\right)},\qquad x>0,$$
其中实幂用 `Real.rpow` 表示。
-/

/-- 第 1-4 题的被积函数
$\dfrac{\arctan x}{x^{k+1/2}(1+x^{k-1/2})}$（$x>0$）。 -/
noncomputable def integrand1_4 (k x : ℝ) : ℝ :=
  Real.arctan x /
    (Real.rpow x (k + (1 / 2 : ℝ)) *
      (1 + Real.rpow x (k - (1 / 2 : ℝ))))

end

end awesome_exams.ma117.final.y2023_fall.p1_4
