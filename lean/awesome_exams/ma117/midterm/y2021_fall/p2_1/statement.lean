module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_1

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 2-1 题

题面：若曲线 `y = x^3 + g x^2 + b x + 1` 有拐点 `(-1, 0)`，则 `b = ?`

答案：`b = 3`（同时 `g = 3`）。
建模要点：`(-1, 0)` 在曲线上给出 `f(-1) = 0`，拐点必要条件给出 `f''(-1) = 0`。
代入得 `-1 + g - b + 1 = 0` 与 `-6 + 2g = 0`，解得 `g = 3, b = 3`；
可验证 `f''(x) = 6x + 6` 在 `x = -1` 两侧确实变号，故确为拐点。
-/

/-- 第 2-1 题：`(-1, 0)` 为三次曲线拐点（函数值为 0 且二阶导为 0）蕴含 `b = 3`。 -/
abbrev p2_1_stmt : Prop :=
  ∀ g b : ℝ, (fun x => x ^ 3 + g * x ^ 2 + b * x + 1) (-1) = 0 →
    deriv (deriv (fun x => x ^ 3 + g * x ^ 2 + b * x + 1)) (-1) = 0 →
    b = 3

end

end awesome_exams.ma117.midterm.y2021_fall.p2_1
