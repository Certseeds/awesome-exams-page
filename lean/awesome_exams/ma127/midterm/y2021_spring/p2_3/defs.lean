module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_3

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-3 的给定对象

题面级数
$$\sum_{n=2}^{\infty}\left(\tan\frac1n-k\ln\left(1-\frac1n\right)\right).$$
这里将指标平移为 $n+2$（`n : ℕ`），使总和从 $n=0$ 起覆盖原级数全部项；
第 $n$ 项记为 `term23 k n`。
由于 $n\ge0$ 时 $1/(n+2)\le1/2<\pi/2$ 且 $1-1/(n+2)\ge1/2>0$，
正切与对数均良定义。
-/

/-- 第 2-3 题级数的通项
$\tan\frac{1}{n+2}-k\ln\left(1-\frac{1}{n+2}\right)$（指标平移后）。 -/
noncomputable def term23 (k : ℝ) (n : ℕ) : ℝ :=
  Real.tan (1 / ((n : ℝ) + 2)) -
    k * Real.log (1 - 1 / ((n : ℝ) + 2))

end

end awesome_exams.ma127.midterm.y2021_spring.p2_3
