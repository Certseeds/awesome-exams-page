module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_1

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-1 的给定对象

区域 $D$ 由 $y=x^2$、$y=0$ 与 $x=2$ 围成，即
$0\le x\le2$ 且 $0\le y\le x^2$。绕 $x$ 轴旋转时用圆盘法，
截面半径为 $y=x^2$，体积为 $\pi\int_0^2(x^2)^2\,dx$。
-/

/-- 第 2-1 题区域的上边界曲线 $y=x^2$。 -/
noncomputable def curve2_1 (x : ℝ) : ℝ :=
  x ^ 2

end

end awesome_exams.ma117.final.y2023_fall.p2_1
