module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p3

@[expose] public section

open Filter Topology
open scoped Topology

/-- 第 3 题研究的函数 `f(x) = x³ / (x² + 1)`。 -/
noncomputable def p3Fun (x : ℝ) : ℝ :=
  x ^ 3 / (x ^ 2 + 1)

/-- 以二阶导数在左右去心邻域严格异号刻画拐点横坐标。 -/
def IsInflectionBySecondDeriv (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  (deriv (deriv f)) x₀ = 0 ∧
    ∃ r : ℝ, 0 < r ∧
      (((∀ x : ℝ, x ∈ Set.Ioo (x₀ - r) x₀ →
            (deriv (deriv f)) x < 0) ∧
          (∀ x : ℝ, x ∈ Set.Ioo x₀ (x₀ + r) →
            (deriv (deriv f)) x > 0)) ∨
        ((∀ x : ℝ, x ∈ Set.Ioo (x₀ - r) x₀ →
            (deriv (deriv f)) x > 0) ∧
          (∀ x : ℝ, x ∈ Set.Ioo x₀ (x₀ + r) →
            (deriv (deriv f)) x < 0)))

/-!
# 2019 秋 MA117 期中 第三大题

题面：设 `f(x) = x³ / (x² + 1)`，
指出其可能存在的拐点、局部极大值与局部极小值，并指出水平、垂直或斜渐近线。

结论：无局部极值；拐点横坐标为 `0`、`√3`、`-√3`。
（参考解答漏写了 `±√3`，此处按数学事实补全。）
唯一斜渐近线为 `y = x`，无水平与垂直渐近线。
-/

/-- 第 3-1 题：无局部极值，三个拐点及其函数值。 -/
abbrev p3_1_stmt : Prop :=
  (∀ x : ℝ, ¬ IsLocalMax p3Fun x ∧ ¬ IsLocalMin p3Fun x) ∧
    IsInflectionBySecondDeriv p3Fun 0 ∧
    IsInflectionBySecondDeriv p3Fun (Real.sqrt 3) ∧
    IsInflectionBySecondDeriv p3Fun (-Real.sqrt 3) ∧
    p3Fun 0 = 0 ∧
    p3Fun (Real.sqrt 3) = 3 * Real.sqrt 3 / 4 ∧
    p3Fun (-Real.sqrt 3) = -(3 * Real.sqrt 3 / 4)

/-- 第 3-2 题：无水平、垂直渐近线，双侧斜渐近线均为 `y = x`。 -/
abbrev p3_2_stmt : Prop :=
  Continuous p3Fun ∧
    (¬ ∃ L : ℝ, Tendsto p3Fun atTop (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto p3Fun atBot (𝓝 L)) ∧
    Tendsto (fun x : ℝ => p3Fun x - x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => p3Fun x - x) atBot (𝓝 0)

end

end awesome_exams.ma117.midterm.y2019_fall.p3
