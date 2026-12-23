module

public import awesome_exams.ma101a.final.y2023_fall.p4.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p4

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 4 题（本题满分 10 分）

原题面：求单位圆的内接等腰三角形面积的最大可能值。

形式化约定：
- 直接采用 `defs.lean` 中的平面几何定义 `IsInscribedIsosceles`（三顶点均在单位圆
  $x^2+y^2=1$ 上且至少有两条边相等）与 `triangleArea`（$\frac12|\det(B-A,C-A)|$）。
- 命题断言：对一切单位圆内接等腰三角形 $(A,B,C)$，其面积均不超过 $3\sqrt3/4$；
  且存在单位圆内接等腰三角形（正三角形）使面积恰好等于 $3\sqrt3/4$。
-/

/-- 第 4 题命题：单位圆内接等腰三角形面积的最大可能值为 $3\sqrt3/4$。 -/
abbrev p4_stmt : Prop :=
  (∀ A B C : Point2, IsInscribedIsosceles A B C →
    triangleArea A B C ≤ 3 * Real.sqrt 3 / 4) ∧
  (∃ A B C : Point2, IsInscribedIsosceles A B C ∧
    triangleArea A B C = 3 * Real.sqrt 3 / 4)

end

end awesome_exams.ma101a.final.y2023_fall.p4
