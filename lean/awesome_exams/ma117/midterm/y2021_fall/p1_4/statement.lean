module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 1-4 题

题面：设函数 `f(x)` 可导，`α = f(x + Δx) - f(x) - f'(x) Δx`，则：
(A) `lim_{Δx → 0} α / Δx = 0`；(B) 该极限为 1；
(C) `lim_{Δx → 0} α / (Δx)^2 = 1`；(D) `lim_{Δx → 0} Δx / α = 0`。

正确选项为 (A)。
建模要点：差商极限同样取去心滤子 `𝓝[≠] (0 : ℝ)`（`Δx = 0` 时分母为 0）。
-/

/-- 第 1-4 题：可微函数在 `x` 处的微分余项 `α` 满足 `α / Δx → 0`。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ f x →
    Filter.Tendsto (fun dx : ℝ => (f (x + dx) - f x - deriv f x * dx) / dx)
      (𝓝[≠] (0 : ℝ)) (𝓝 0)

end

end awesome_exams.ma117.midterm.y2021_fall.p1_4
