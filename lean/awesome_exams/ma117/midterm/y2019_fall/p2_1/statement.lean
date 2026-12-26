module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_1

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 2-1 题（选择题）

原题面：Which of the following functions is not differentiable at $x=0$?

- (A) $|x|\sin|x|$
- (B) $|x|\sin(\sqrt{|x|})$
- (C) $\cos|x|$
- (D) $\cos\sqrt{|x|}$

官方答案：D。

`p2_1_stmt` 精确刻画 D 为正确项：
(D) `cos (√|x|)` 在 `0` 处不可导（右差商极限 `-1/2`、左差商极限 `+1/2`），
且 (A)、(B)、(C) 三个函数都在 `0` 处可导（导数均为 `0` 或 `-sin 0 = 0`）。
-/

/-- 第 2-1 题：仅 (D) `cos √( |x| )` 在 `0` 处不可导，
其余三个选项在 `0` 处均可导。 -/
abbrev p2_1_stmt : Prop :=
  (¬ DifferentiableAt ℝ (fun x : ℝ => Real.cos (Real.sqrt |x|)) 0) ∧
    DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin |x|) 0 ∧
    DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin (Real.sqrt |x|)) 0 ∧
    DifferentiableAt ℝ (fun x : ℝ => Real.cos |x|) 0

end

end awesome_exams.ma117.midterm.y2019_fall.p2_1
