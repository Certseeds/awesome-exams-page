module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2020_fall.p2_5

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 2-5 题

题面：`lim_{s → a} (√(s²+1) - √(a²+1)) / (s - a)`。

答案：`a / √(a² + 1)`（即函数 `√(s²+1)` 在 `s = a` 处的导数）。使用去心邻域 `𝓝[≠] a`。
-/

/-- 第 2-5 题：差商在去心邻域下的极限。 -/
abbrev p2_5_stmt : Prop :=
  ∀ a : ℝ,
    Tendsto (fun s : ℝ => (Real.sqrt (s ^ 2 + 1) - Real.sqrt (a ^ 2 + 1)) / (s - a))
      (𝓝[≠] a) (𝓝 (a / Real.sqrt (a ^ 2 + 1)))

end

end awesome_exams.ma117.midterm.y2020_fall.p2_5
