module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_4

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 2-4 题

题面：质点在球面 `x² + y² + z² = 13²` 上运动，`t = t₀` 时 `x = 3, y = 4, z = 12, y'(t₀) = 3`，
求 `z'(t₀)`。原题回忆版漏给了 `x'(t₀)`，官方答案隐含 `x'(t₀) = 4`（对应 3-4-12 与 3-4-5 比例），
此处按规格补入前提 `HasDerivAt x 4 t₀`。

对球面方程求导：`2*x*x' + 2*y*y' + 2*z*z' = 0`，代入得 `2*3*4 + 2*4*3 + 2*12*z' = 0`，解得 `z' = -2`。
-/

/-- 第 2-4 题：球面约束下由链式法则求 `z'(t₀) = -2`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (x y z : ℝ → ℝ) (t₀ zp : ℝ),
    HasDerivAt x 4 t₀ →
      HasDerivAt y 3 t₀ →
      HasDerivAt z zp t₀ →
      x t₀ = 3 →
      y t₀ = 4 →
      z t₀ = 12 →
      (∀ t : ℝ, x t ^ 2 + y t ^ 2 + z t ^ 2 = 13 ^ 2) →
      zp = -2

end

end awesome_exams.ma117.midterm.y2020_fall.p2_4
