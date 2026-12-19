module

public import awesome_exams.ma101a.final.y2023_fall.p4.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p4

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 4 题（本题满分 10 分）

原题面：求单位圆的内接等腰三角形面积的最大可能值。

形式化约定：

- 由 `defs.lean` 中的参数化说明，所有单位圆内接等腰三角形的面积由
  $A(\theta)=\sin\theta(1-\cos\theta)$（$\theta\in[0,\pi]$）给出。
- 命题断言对所有 $\theta\in[0,\pi]$ 有 $A(\theta)\le 3\sqrt3/4$，并在
  $\theta=2\pi/3$ 处取到等号；故最大可能值为 $3\sqrt3/4$，取到于正三角形
  （等边三角形）情形。
-/

/-- 第 4 题命题：单位圆内接等腰三角形面积的最大值为 $3\sqrt3/4$，
且在 $\theta=2\pi/3$（等边三角形）处取到。 -/
abbrev p4_stmt : Prop :=
  (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → area θ ≤ 3 * Real.sqrt 3 / 4) ∧
    area (2 * Real.pi / 3) = 3 * Real.sqrt 3 / 4

end

end awesome_exams.ma101a.final.y2023_fall.p4
