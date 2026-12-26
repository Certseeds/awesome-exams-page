module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 1-5 题

题面：若函数 `f(x) = |x| g(x)` 在 `x = 0` 处可导，则必有：
(A) `lim_{x → 0+} g(x) = lim_{x → 0-} g(x)`；
(B) `lim_{x → 0} g'(x) = g'(0)`；
(C) `lim_{x → 0+} g(x) = -lim_{x → 0-} g(x)`；
(D) `lim_{x → 0} g'(x) = g(0)`。

正确选项为 (C)。
建模要点：`g` 本身未必在 0 可导，故结论不直接写 `deriv g`；由于 `f(0) = |0| * g 0 = 0`，
差商 `(f(x) - f(0)) / x = |x| * g x / x` 在 `x ≠ 0` 时等于 `sgn x * g x`。
若左右极限分别为 `L` 与 `-L`，即等价于 C 选项的右极限等于左极限的相反数。
-/

/-- 第 1-5 题：`|x| * g x` 在 0 可导蕴含 `g` 的右极限与左极限互为相反数。 -/
abbrev p1_5_stmt : Prop :=
  ∀ g : ℝ → ℝ, DifferentiableAt ℝ (fun x => |x| * g x) 0 →
    ∃ L : ℝ,
      Filter.Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
      Filter.Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 (-L))

end

end awesome_exams.ma117.midterm.y2021_fall.p1_5
