module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p3

@[expose] public section

/-!
# MA117 2023 秋 期末 第三题 的给定对象

第一象限内由 $y=\sqrt{x}$、$x$ 轴及直线 $y=x-2$ 围成的区域：
- 下边界在 $0\le x\le2$ 为 $y=0$，在 $2\le x\le4$ 为 $y=x-2$，
  即 $y=\max(0,x-2)$；
- 上边界为 $y=\sqrt{x}$；
- $y=\sqrt{x}$ 与 $y=x-2$ 交于 $(4,2)$，与 $x$ 轴交于 $(0,0)$；
  $y=x-2$ 与 $x$ 轴交于 $(2,0)$。

故面积可写为 $\int_0^4(\sqrt{x}-\max(0,x-2))\,dx$。
-/

/-- 第 3 题区域的上边界 $y=\sqrt{x}$。 -/
noncomputable def upper3 (x : ℝ) : ℝ :=
  Real.sqrt x

/-- 第 3 题区域的下边界，在 $x<2$ 为 $0$，在 $x\ge2$ 为 $x-2$。 -/
noncomputable def lower3 (x : ℝ) : ℝ :=
  max 0 (x - 2)

end

end awesome_exams.ma117.final.y2023_fall.p3
